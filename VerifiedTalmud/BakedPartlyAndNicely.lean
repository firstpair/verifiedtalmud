import VerifiedTalmud.Catalog
/-! 50b:18. The first flag marks dough already partly cooked, the second that it is then baked. Tufinei is read as “baked when partly cooked” (na). Rebbi reads “baked nicely” (naeh), Rabbi Yosei “baked abundantly”; the Gemara concludes that a reader may hold both “partly cooked” and “nicely”, which together the flags model. -/
namespace Talmud.BakedPartlyAndNicely
open Catalog

def words : List String := ["כתנאי", "(ויקרא", "ו,", "יד)", "תופיני", "תאפינה", "נא", "רבי", "אומר", "תאפינה", "נאה", "רבי", "יוסי", "אומר", "תאפינה", "רבה", "אית", "ליה", "נא", "ואית", "ליה", "נאה"]

abbrev baked (partlyCooked thenBaked : Bool) : Bool := partlyCooked && thenBaked
abbrev holdsBoth (na naeh : Bool) : Bool := na && naeh

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 7).take 1 = ["רבי"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 11).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 4).take 3 = ["תופיני", "תאפינה", "נא"]) ∧
    (baked true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 16).take 6 = ["אית", "ליה", "נא", "ואית", "ליה", "נאה"]) ∧
    (holdsBoth true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.BakedPartlyAndNicely
