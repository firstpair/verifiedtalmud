import VerifiedTalmud.Catalog
/-! 13b:2. Consider only remission on the ground of repentance. Comparing the heavenly and earthly courts separates them exactly in the case of repentance. Ask whether the other penalty could be remitted on either of the two assumptions about repentance. Possibility of such release tracks the category included in Rabbi Akiva’s account, without requiring actual repentance. -/
namespace Talmud.AkivaAndTheTwoCourts
open Catalog

def words : List String := ["ר\"ע", "אומר", "חייבי", "כריתות", "ישנו", "בכלל", "מלקות", "ארבעים", "שאם", "עשו", "תשובה", "ב\"ד", "של", "מעלה", "מוחלין", "להן", "חייבי", "מיתות", "ב\"ד", "אינו", "בכלל", "מלקות", "ארבעים", "שאם", "עשו", "תשובה", "אין", "ב\"ד", "של", "מטה", "מוחלין", "להן"]

def remits (heaven repentance : Bool) := heaven && repentance

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 1 = ["ר\"ע"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 8).take 8 = ["שאם", "עשו", "תשובה", "ב\"ד", "של", "מעלה", "מוחלין", "להן"] ∧
     (words.drop 23).take 9 = ["שאם", "עשו", "תשובה", "אין", "ב\"ד", "של", "מטה", "מוחלין", "להן"]) ∧
    (remits true r ≠ remits false r ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 2).take 6 = ["חייבי", "כריתות", "ישנו", "בכלל", "מלקות", "ארבעים"] ∧
     (words.drop 16).take 7 = ["חייבי", "מיתות", "ב\"ד", "אינו", "בכלל", "מלקות", "ארבעים"]) ∧
    ((remits h false = true ∨ remits h true = true) ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.AkivaAndTheTwoCourts
