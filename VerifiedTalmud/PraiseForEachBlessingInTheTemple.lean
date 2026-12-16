import VerifiedTalmud.Catalog
/-! 40b:1–2. The baraita appeals to Nehemiah. The pair counts ordinary amen responses and separate expressions of praise respectively. Each blessing receives its own praise. With two or more blessings the number of praises exceeds one. -/
namespace Talmud.PraiseForEachBlessingInTheTemple
open Catalog

def paragraph1 : List String := ["וכל", "כך", "למה", "לפי", "שאין", "עונין", "אמן", "במקדש"]
def paragraph2 : List String := ["תנו", "רבנן", "מנין", "שאין", "עונין", "אמן", "במקדש", "שנא'", "(נחמיה", "ט,", "ה)", "קומו", "וברכו", "את", "ה'", "אלהיכם", "מן", "העולם", "ועד", "העולם", "ומנין", "שעל", "כל", "ברכה", "וברכה", "תהלה", "שנאמר", "(נחמיה", "ט,", "ה)", "[ויברכו", "שם", "כבודך]", "ומרומם", "על", "כל", "ברכה", "ותהלה", "על", "כל", "ברכה", "וברכה", "תן", "לו", "תהלה"]

def words : List String := paragraph1 ++ paragraph2
abbrev responses124 (blessings : Nat) := (0,blessings)

def inPassage (p : Person) : Bool :=
  if p = «nehemiah» then decide ((words.drop 16).take 1 = ["(נחמיה"]) else
  false

theorem textualCase  :
    (inPassage «nehemiah» = true ∧
     (words.drop 3).take 5 = ["לפי", "שאין", "עונין", "אמן", "במקדש"] ∧
     (words.drop 10).take 5 = ["מנין", "שאין", "עונין", "אמן", "במקדש"] ∧
     (words.drop 19).take 2 = ["קומו", "וברכו"]) ∧
    (responses124 1 = (0,1)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «nehemiah» = true ∧
     (words.drop 46).take 7 = ["על", "כל", "ברכה", "וברכה", "תן", "לו", "תהלה"]) ∧
    (1 < n → (responses124 n).2 > 1 ∧ (responses124 n).1 = 0) := by
  refine ⟨by decide, ?_⟩
  unfold responses124
  omega

end Talmud.PraiseForEachBlessingInTheTemple
