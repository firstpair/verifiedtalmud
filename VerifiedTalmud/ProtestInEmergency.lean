import VerifiedTalmud.Catalog
/-! 17b:15. The flag marks a time of emergency. Rabbi Abba bar Memel holds that an absent protest is valid in principle. He explains the Mishnah as taught for a time of emergency. -/
namespace Talmud.ProtestInEmergency
open Catalog

def words : List String := ["אמר", "רבי", "אבא", "בר", "ממל", "לעולם", "קסבר", "מחאה", "שלא", "בפניו", "הויא", "מחאה", "ומתניתין", "בשעת", "חירום", "שנו"]

abbrev reaches (emergency : Bool) := !emergency

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((words.drop 2).take 3 = ["אבא", "בר", "ממל"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     (words.drop 7).take 5 = ["מחאה", "שלא", "בפניו", "הויא", "מחאה"]) ∧
    (reaches false = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (e : Bool) :
    (inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     (words.drop 12).take 4 = ["ומתניתין", "בשעת", "חירום", "שנו"]) ∧
    (reaches e = false ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ProtestInEmergency
