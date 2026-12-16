
# Delayed Substitution

After a talk to my classmates and further investigation,
I found that we can actually directly delay the substitution using

```hs
data Val
  = ...
  | VD ~Val

subst :: Sub -> Val -> Val
subst s (VD v) = VD (substStrictly s v) 
                  -- ^ This is in a delayed field, 
                  -- so substStrictly is not called until we force the value.
...

frc :: Val -> Val
frc (VD v) = frc v
...
```

And it is really simple and fast.
