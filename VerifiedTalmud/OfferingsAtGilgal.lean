import VerifiedTalmud.Catalog
/-! 118a:7–9. The first flag marks a compulsory offering, the second one with a fixed time, like the Paschal offering. The first flag marks impurity from a corpse, the second that he is uncircumcised. The verse is needed for this ruling, which Rabbi Yoḥanan reports. -/
namespace Talmud.OfferingsAtGilgal
open Catalog

def paragraph7 : List String := ["אמר", "מר", "רבי", "שמעון", "אומר", "וכו':", "מ\"ט", "דרבי", "שמעון", "דכתיב", "(יהושע", "ה,", "י)", "ויעשו", "בני", "ישראל", "את", "הפסח", "בגלגל"]
def paragraph8 : List String := ["פשיטא", "אלא", "הא", "קמ\"ל", "דחובות", "כעין", "פסח", "הוא", "דקרב", "הא", "לאו", "כעין", "פסח", "לא", "קרב", "ואידך"]
def paragraph9 : List String := ["מיבעי", "ליה", "לכדרבי", "יוחנן", "דא\"ר", "יוחנן", "משום", "רבי", "בנאה", "ערל", "מקבל", "הזאה"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev offeredAtGilgal (compulsory fixedTime : Bool) := compulsory && fixedTime
abbrev receivesSprinkling (corpseImpure _uncircumcised : Bool) := corpseImpure

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 7).take 3 = ["דרבי", "שמעון", "דכתיב"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 40).take 4 = ["יוחנן", "משום", "רבי", "בנאה"]) else
  if p = «rabbi-bannaah» then decide ((words.drop 43).take 2 = ["בנאה", "ערל"]) else
  false

theorem textualCase (c f : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-bannaah» = true ∧
     (words.drop 23).take 5 = ["דחובות", "כעין", "פסח", "הוא", "דקרב"]) ∧
    (offeredAtGilgal c f = true ↔ (c = true ∧ f = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases f <;> decide

theorem consequence (u : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-bannaah» = true ∧
     (words.drop 44).take 3 = ["ערל", "מקבל", "הזאה"]) ∧
    (receivesSprinkling true true = true ∧ receivesSprinkling false u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.OfferingsAtGilgal
