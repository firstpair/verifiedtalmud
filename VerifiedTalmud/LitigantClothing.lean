import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.LitigantClothing
open Catalog
set_option autoImplicit false

def matchDress (p : Person) (a b u v : Nat) := p=«rabbi-yishmael-b-elisha» ∧ ((u=b ∧ v=b) ∨ (u=a ∧ v=a))

def attribution8 : List String := ["אָמַר", "רִבִּי", "יוּדָן.", "שָׁמַעְתִּי", "שֶׁאִם", "רָצָה", "הַדַּיָין", "לְהוֹשִׁיב", "אֶת", "שְׁנֵיהֶן", "מוֹשִׁיב.", "הָאָסוּר", "שֶׁלֹּא", "יְהֵא", "זֶה", "עוֹמֵד", "וְזֶה", "יוֹשֵׁב.", "זֶה", "מְדַבֵּר", "כָּל", "צוֹרְכוֹ", "וְזֶה", "אוֹמֵר", "לוֹ.", "קַצֵּר", "דְּבָרֶיךָ.", "רִבִּי", "יִשְׁמָעֵאל", "אוֹמֵר.", "אוֹמְרִין", "לוֹ.", "לְבוֹשׁ", "כְּשֶׁלּוֹבֵשׁ.", "אוֹ", "הַלְבִּישֵׁהוּ", "כְשֶׁאַתָּה", "לוֹבֵשׁ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yudan» then decide ((attribution8.drop 1).take 2 = ["רִבִּי", "יוּדָן."]) else
  false

theorem outcome (a b u v : Nat) (x : matchDress «rabbi-yishmael-b-elisha» a b u v) : (participant «rabbi-yudan» = true) ∧
    (u=v ∧ (u=a ∨ v=b)) := by
  refine ⟨by decide, ?_⟩
  unfold matchDress at *
  grind

theorem distinct (a b u v : Nat) (x : matchDress «rabbi-yishmael-b-elisha» a b u v) (h : a≠b) : (participant «rabbi-yudan» = true) ∧
    ((u≠a ↔ v=b) ∧ (u=a ↔ v≠b)) := by
  refine ⟨by decide, ?_⟩
  unfold matchDress at *
  grind

end Talmud.LitigantClothing
