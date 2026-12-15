import VerifiedTalmud.Catalog
/-! 140a:8–9. First flag: the offering only enables; second: it is compared to the atoning one. Inside the Temple the Torah made the enabling offering like the atoning one. First flag: the bird is a tereifa; second: the scapegoat’s rule applies to it. Outside offerings follow the same comparison, so the enabling birds share the scapegoat’s exclusion of tereifot. School of Rabbi Yishmael taken as rabbi-yishmael-b-elisha. -/
namespace Talmud.EnablingLikeAtoningOutsideTheTemple
open Catalog

def paragraph8 : List String := ["דתנא", "דבי", "רבי", "ישמעאל", "נאמר", "מכשיר", "ומכפר", "בפנים", "ונאמר", "מכשיר", "ומכפר", "בחוץ"]
def paragraph9 : List String := ["מה", "מכשיר", "ומכפר", "האמור", "בפנים", "עשה", "בו", "מכשיר", "כמכפר", "אף", "מכשיר", "ומכפר", "האמור", "בחוץ", "עשה", "בו", "מכשיר", "כמכפר"]

def words : List String := paragraph8 ++ paragraph9
abbrev treatedLikeAtoning (enabling compared : Bool) : Bool := !enabling || compared
abbrev leperBirdFit (tereifa scapegoatRule : Bool) : Bool := !(tereifa && scapegoatRule)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 2).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 4).take 4 = ["נאמר", "מכשיר", "ומכפר", "בפנים"]) ∧
    (treatedLikeAtoning true true = true ∧ treatedLikeAtoning true false = false ∧ treatedLikeAtoning false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 21).take 9 = ["אף", "מכשיר", "ומכפר", "האמור", "בחוץ", "עשה", "בו", "מכשיר", "כמכפר"]) ∧
    (leperBirdFit true true = false ∧ leperBirdFit false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.EnablingLikeAtoningOutsideTheTemple
