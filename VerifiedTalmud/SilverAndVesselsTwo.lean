import VerifiedTalmud.Catalog
/-! 39b:13–14. The comparison transfers the minimum of two from vessels. With both words written, an item must be two and significant. -/
namespace Talmud.SilverAndVesselsTwo
open Catalog

def paragraph13 : List String := ["אלא", "אמר", "לך", "רב", "כסף", "כי", "אתא", "מעיקרא", "לכפירה", "הוא", "דאתא", "דא\"כ", "לכתוב", "רחמנא", "כי", "יתן", "איש", "אל", "רעהו", "כלים", "לשמור", "ואנא", "אמינא", "מה", "כלים", "שנים", "אף", "כל", "שנים", "כסף", "דכתב", "רחמנא", "למה", "לי", "אם", "אינו", "ענין", "לטענה", "תנהו", "ענין", "לכפירה"]
def paragraph14 : List String := ["ושמואל", "אמר", "לך", "אי", "כתב", "רחמנא", "כלים", "ולא", "כתב", "כסף", "הוה", "אמינא", "מאי", "כלים", "שנים", "אף", "כל", "שנים", "אבל", "דבר", "חשוב", "לא", "בעינן", "קמ\"ל"]

def words : List String := paragraph13 ++ paragraph14
abbrev claimCounts (two significant : Bool) := two && significant

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 2).take 2 = ["לך", "רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 41).take 1 = ["ושמואל"]) else
  false

theorem textualCase (k c : Nat) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 23).take 6 = ["מה", "כלים", "שנים", "אף", "כל", "שנים"]) ∧
    (k = 2 → c = k → c = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 59).take 5 = ["אבל", "דבר", "חשוב", "לא", "בעינן"]) ∧
    (claimCounts t s = true ↔ t = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

end Talmud.SilverAndVesselsTwo
