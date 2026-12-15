import VerifiedTalmud.Catalog
/-! 57a:3–5. Use the school of Rabbi Yannai’s premise transferring the benefit restriction from consecrated offerings. Assume the school of Rabbi Yishmael’s transfer of the inside parity to the outside pair. The birds enable and the heifer atones. -/
namespace Talmud.TheHeiferAndTheBirdsOutside
open Catalog

def paragraph3 : List String := ["בעגלה", "ערופה", "מנלן", "אמרי", "דבי", "רבי", "ינאי", "כפרה", "כתיב", "בה", "כקדשים"]
def paragraph4 : List String := ["ציפורי", "מצורע", "מנלן", "דתנא", "דבי", "רבי", "ישמעאל", "נאמר", "מכשיר", "ומכפר", "מבפנים", "ונאמר", "מכשיר", "ומכפר", "מבחוץ"]
def paragraph5 : List String := ["מה", "מכשיר", "ומכפר", "האמור", "בפנים", "עשה", "בו", "מכשיר", "כמכפר", "אף", "מכשיר", "ומכפר", "האמור", "בחוץ", "עשה", "בו", "מכשיר", "כמכפר"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev sameRestriction (enabling atoning : Prop) := enabling ↔ atoning

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 5).take 2 = ["רבי", "ינאי"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 16).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (offerings heifer : Prop) (h : offerings) (comparison : offerings → heifer) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 3).take 8 = ["אמרי", "דבי", "רבי", "ינאי", "כפרה", "כתיב", "בה", "כקדשים"]) ∧
    (heifer) := by
  refine ⟨by decide, ?_⟩
  exact comparison h

theorem consequence (insideEnable insideAtone birds heifer : Prop) (inside : sameRestriction insideEnable insideAtone) (transfer : sameRestriction insideEnable insideAtone → sameRestriction birds heifer) (h : heifer) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 14).take 4 = ["דתנא", "דבי", "רבי", "ישמעאל"] ∧
     (words.drop 35).take 9 = ["אף", "מכשיר", "ומכפר", "האמור", "בחוץ", "עשה", "בו", "מכשיר", "כמכפר"]) ∧
    (birds) := by
  refine ⟨by decide, ?_⟩
  exact (transfer inside).mpr h

end Talmud.TheHeiferAndTheBirdsOutside
