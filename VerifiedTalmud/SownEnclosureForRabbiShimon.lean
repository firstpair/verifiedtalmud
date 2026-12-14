import VerifiedTalmud.Catalog
/-! 23b:16–17. The first flag marks a vessel that rested in those areas when Shabbat began, the second one that rested in a house. For vessels that rested in them they are one domain; vessels from the house are excluded. The first flag marks a greater part sown, the second an enclosure made for dwelling. Once most of it is sown, the remaining part counts as the minor part of a garden, so even on Rabbi Shimon’s view carrying is forbidden. -/
namespace Talmud.SownEnclosureForRabbiShimon
open Catalog

def paragraph16 : List String := ["כמאן", "כרבי", "שמעון", "דתנן", "ר'", "שמעון", "אומר", "אחד", "גגות", "ואחד", "חצירות", "ואחד", "קרפיפות", "רשות", "אחת", "הן", "לכלים", "ששבתו", "בתוכן", "ולא", "לכלים", "ששבתו", "בתוך", "הבית"]
def paragraph17 : List String := ["לר\"ש", "נמי", "כיון", "דנזרע", "רובו", "הוי", "ההוא", "מעוטא"]

def words : List String := paragraph16 ++ paragraph17
abbrev mayMoveVessel (restedOutside fromHouse : Bool) := restedOutside && !fromHouse
abbrev karpefPermitted (majoritySown dwellingEnclosure : Bool) := dwellingEnclosure && !majoritySown

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 4).take 4 = ["ר'", "שמעון", "אומר", "אחד"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 13).take 6 = ["רשות", "אחת", "הן", "לכלים", "ששבתו", "בתוכן"]) ∧
    (mayMoveVessel true false = true ∧ mayMoveVessel r true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (d : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 26).take 6 = ["כיון", "דנזרע", "רובו", "הוי", "ההוא", "מעוטא"]) ∧
    (karpefPermitted true d = false ∧ karpefPermitted false true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.SownEnclosureForRabbiShimon
