import VerifiedTalmud.Catalog
/-! 14b:1–2. For Rabbi Yitzhak, named at 14a:7, compare two proposed routes for the full sibling case, the opening term and inference from the warning. The Rabbis use the term to separate blending and applying. Test whether exactly one count results under grouped versus separate accounting. -/
namespace Talmud.TwoUsesOfTheOpeningSisterTerm
open Catalog

def paragraph1 : List String := ["מאחותו", "דרישא"]
def paragraph2 : List String := ["ואידך", "ההוא", "מיבעי", "ליה", "לחלק", "כרת", "למפטם", "ולסך"]

def words : List String := paragraph1 ++ paragraph2
def context14ap7 : List String := ["ור'", "יצחק", "הא", "מנא", "ליה", "נפקא", "ליה", "מק\"ו", "דתניא", "אמר", "ר\"ע", "שאלתי", "את", "רבן", "גמליאל", "ורבי", "יהושע", "באיטליז", "של", "עימאום", "שהלכו", "ליקח", "בהמה", "למשתה", "בנו", "של", "ר\"ג", "הבא", "על", "אחותו", "שהיא", "אחות", "אביו", "שהיא", "אחות", "אמו", "מהו", "[אינו]", "חייב", "על", "כולן", "אלא", "אחת", "או", "חייב", "על", "כל", "אחת", "ואחת"]
abbrev covered2006 (opening warning : Bool) := opening || warning
abbrev oil2006 (divide blend applyOil : Bool) := (blend || applyOil) && (!divide || blend != applyOil)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((context14ap7.drop 0).take 2 = ["ור'", "יצחק"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 0).take 2 = ["מאחותו", "דרישא"]) ∧
    (covered2006 true w ≠ covered2006 false w ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (b a : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 2).take 8 = ["ואידך", "ההוא", "מיבעי", "ליה", "לחלק", "כרת", "למפטם", "ולסך"]) ∧
    (oil2006 true b a ≠ oil2006 false b a ↔ b = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases a <;> decide

end Talmud.TwoUsesOfTheOpeningSisterTerm
