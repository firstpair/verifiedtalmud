import VerifiedTalmud.Catalog
/-! 29b:10–11. The first flag marks Rabbi Shimon’s view, the second the seventh day of ziva. Rabbi Shimon forbids it lest she bleed that day and fall into doubt. He is taken to be Rabbi Shimon bar Yoḥai. Ninety-five, beginning with one every night of the first week. -/
namespace Talmud.SeventhDayOfZivaAndTheImmersions
open Catalog

def paragraph10 : List String := ["רבי", "שמעון", "היא", "דאמר", "אסור", "לעשות", "כן", "שמא", "תבא", "לידי", "ספק", "לאורתא", "תשמש", "כשראתה", "בערב"]
def paragraph11 : List String := ["ומטבילין", "אותה", "תשעים", "וחמש", "טבילות", "שבוע", "קמא", "מטבילין", "אותה", "בלילותא", "אימר", "יולדת", "זכר", "היא"]

def words : List String := paragraph10 ++ paragraph11
abbrev mayHaveRelations (shimon seventhDay : Bool) : Bool := !(shimon && seventhDay)
abbrev immersions (firstWeek rest : Nat) : Nat := firstWeek + rest

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 7 = ["רבי", "שמעון", "היא", "דאמר", "אסור", "לעשות", "כן"]) ∧
    (mayHaveRelations true true = false ∧ mayHaveRelations false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 15).take 5 = ["ומטבילין", "אותה", "תשעים", "וחמש", "טבילות"]) ∧
    (immersions 7 88 = 95) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SeventhDayOfZivaAndTheImmersions
