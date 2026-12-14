import VerifiedTalmud.Catalog
/-! 22a:5–7. Number days so that tomorrow is one more than today. One for the righteous and one for the wicked, as the answer to the question about the dual form states. -/
namespace Talmud.TodayToDoTomorrowReward
open Catalog

def paragraph5 : List String := ["והיינו", "דא\"ר", "יהושע", "בן", "לוי", "מאי", "דכתיב", "(דברים", "ז,", "יא)", "אשר", "אנכי", "מצוך", "היום", "לעשותם", "היום", "לעשותם", "ולא", "למחר", "לעשותם", "היום", "לעשותם", "למחר", "לקבל", "שכרם"]
def paragraph6 : List String := ["א\"ר", "חגי", "ואיתימא", "ר'", "שמואל", "בר", "נחמני", "מאי", "דכתיב", "(שמות", "לד,", "ו)", "ארך", "אפים", "ארך", "אף", "מבעי", "ליה"]
def paragraph7 : List String := ["אלא", "ארך", "אפים", "לצדיקים", "ארך", "אפים", "לרשעים:"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 2).take 3 = ["יהושע", "בן", "לוי"]) else
  if p = «rabbi-haggai» then decide ((words.drop 26).take 1 = ["חגי"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 29).take 3 = ["שמואל", "בר", "נחמני"]) else
  false

theorem textualCase (d r : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-haggai» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 20).take 5 = ["היום", "לעשותם", "למחר", "לקבל", "שכרם"]) ∧
    (r = d + 1 → d < r) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (j w : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-haggai» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 44).take 6 = ["ארך", "אפים", "לצדיקים", "ארך", "אפים", "לרשעים:"]) ∧
    (j = 1 → w = 1 → j + w = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TodayToDoTomorrowReward
