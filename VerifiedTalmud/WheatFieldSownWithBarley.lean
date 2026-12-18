import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 106b:16–17. The first flag says he switches to a crop that weakens the field less (wheat to barley), the second that one follows Rabban Shimon ben Gamliel (the Mishnaic, second of that name). The Rabbis allow only the lighter switch; Rabban Shimon forbids it too. Rav Ḥisda explains: “the remnant of Israel shall not do iniquity”; the cultivator must keep to what he agreed, even when the owner loses nothing. -/
namespace Talmud.WheatFieldSownWithBarley
open Catalog

def paragraph16 : List String := ["מתני׳", "המקבל", "שדה", "מחבירו", "לזרעה", "שעורים", "לא", "יזרענה", "חטים", "חטים", "יזרענה", "שעורים", "רשב\"ג", "אוסר", "תבואה", "לא", "יזרענה", "קטנית", "קטנית", "יזרענה", "תבואה", "ורשב\"ג", "אוסר:"]
def paragraph17 : List String := ["גמ׳", "א\"ר", "חסדא", "מ\"ט", "דרשב\"ג", "דכתיב", "(צפניה", "ג,", "יג)", "שארית", "ישראל", "לא", "יעשו", "עולה", "ולא", "ידברו", "כזב", "ולא", "ימצא", "בפיהם", "לשון", "תרמית"]

def words : List String := paragraph16 ++ paragraph17
abbrev maySwitchCrop (toLighterCrop rsbgView : Bool) : Bool := toLighterCrop && !rsbgView

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 12).take 1 = ["רשב\"ג"]) else
  if p = «rav-chisda» then decide ((words.drop 25).take 1 = ["חסדא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «zephaniah» then decide ((paragraph17.drop 6).take 1 = ["(צפניה"]) else
  false

theorem textualCase (a b : Bool) :
    (participant «zephaniah» = true) ∧
    ((inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 9).take 5 = ["חטים", "יזרענה", "שעורים", "רשב\"ג", "אוסר"]) ∧
    (maySwitchCrop a b = true ↔ (a = true ∧ b = false))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (participant «zephaniah» = true) ∧
    ((inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 32).take 8 = ["שארית", "ישראל", "לא", "יעשו", "עולה", "ולא", "ידברו", "כזב"]) ∧
    (maySwitchCrop true true = false ∧ maySwitchCrop true false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WheatFieldSownWithBarley
