import VerifiedTalmud.Catalog
/-! 15b:4–5. In the first baraita Job was a pious gentile who began to curse when afflicted, and God doubled his reward in this world; r is the reward he was due. The flag marks the view placing Job in the generation of the judges, which makes him an Israelite; whether Job was Jewish is a dispute between tanna’im. -/
namespace Talmud.JobAmongTheNations
open Catalog

def paragraph4 : List String := ["מיתיבי", "חסיד", "היה", "באומות", "העולם", "ואיוב", "שמו", "ולא", "בא", "לעולם", "אלא", "כדי", "לקבל", "שכרו", "הביא", "הקב\"ה", "עליו", "יסורין", "התחיל", "מחרף", "ומגדף", "כפל", "לו", "הקב\"ה", "שכרו", "בעוה\"ז", "[כדי]", "לטרדו", "מן", "העולם", "הבא"]
def paragraph5 : List String := ["תנאי", "היא", "דתניא", "רבי", "אלעזר", "אומר", "איוב", "בימי", "שפוט", "השופטים", "היה", "שנאמר", "(איוב", "כז,", "יב)", "הן", "אתם", "כולכם", "חזיתם", "ולמה", "זה", "הבל", "תהבלו", "איזה", "דור", "שכולו", "הבל", "הוי", "אומר", "זה", "דורו", "של", "שפוט", "השופטים"]

def words : List String := paragraph4 ++ paragraph5
abbrev jobIsraelite (judgesGeneration : Bool) : Bool := judgesGeneration
abbrev worldlyReward (reward : Nat) : Nat := 2 * reward

def inPassage (p : Person) : Bool :=
  if p = «job-of-uz» then decide ((words.drop 5).take 1 = ["ואיוב"]) else
  false

theorem textualCase (r : Nat) :
    (inPassage «job-of-uz» = true ∧
     (words.drop 21).take 5 = ["כפל", "לו", "הקב\"ה", "שכרו", "בעוה\"ז"]) ∧
    (worldlyReward r = r + r) := by
  refine ⟨by decide, ?_⟩
  unfold worldlyReward
  omega

theorem consequence  :
    (inPassage «job-of-uz» = true ∧
     (words.drop 37).take 5 = ["איוב", "בימי", "שפוט", "השופטים", "היה"]) ∧
    (jobIsraelite true = true ∧ jobIsraelite false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JobAmongTheNations
