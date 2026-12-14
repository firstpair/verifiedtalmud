import VerifiedTalmud.Catalog
/-! 58b:4–5. If the bell is a vessel it should be susceptible without a clapper; if it is not, can a clapper make it one? The model answers that a clapper does make it susceptible. “Everything that may abide the fire” includes even speech, that is sound; a metal object that makes sound is susceptible. Rabbi Yonatan here is the Amora quoted by Rabbi Shmuel bar Naḥmani. -/
namespace Talmud.ClapperMakesTheBellAVessel
open Catalog

def paragraph4 : List String := ["מה", "נפשך", "אי", "מנא", "הוא", "אע\"פ", "דלית", "ליה", "עינבל", "אי", "לאו", "מנא", "הוא", "עינבל", "משוי", "ליה", "מנא"]
def paragraph5 : List String := ["אין", "כדר'", "שמואל", "בר", "נחמני", "א\"ר", "יונתן", "דאמר", "ר'", "שמואל", "בר", "נחמני", "אמר", "ר'", "יונתן", "מנין", "למשמיע", "קול", "בכלי", "מתכות", "שהוא", "טמא", "שנאמר", "(במדבר", "לא,", "כג)", "כל", "דבר", "אשר", "יבא", "באש", "תעבירו", "באש", "אפי'", "דיבור", "יבא", "באש"]

def words : List String := paragraph4 ++ paragraph5
abbrev susceptible (isVessel hasClapper : Bool) : Bool := isVessel || hasClapper

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 19).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 23).take 1 = ["יונתן"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 13).take 4 = ["עינבל", "משוי", "ליה", "מנא"]) ∧
    (susceptible false c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 32).take 7 = ["מנין", "למשמיע", "קול", "בכלי", "מתכות", "שהוא", "טמא"]) ∧
    (susceptible v true = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.ClapperMakesTheBellAVessel
