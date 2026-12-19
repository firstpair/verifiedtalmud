import VerifiedTalmud.Catalog
/-! 92a:19–20. Rabbi Elazar compares false speech to idolatry by pairing expressions from Genesis and Jeremiah. This classifies an analogy, without equating legal liabilities. The next saying by the same speaker uses a separate verbal association in Habakkuk. -/
namespace Talmud.ElazarPairedWarnings
open Catalog

def paragraph19 : List String := ["ואמר", "רבי", "אלעזר", "כל", "המחליף", "בדבורו", "כאילו", "עובד", "ע\"ז", "כתיב", "הכא", "(בראשית", "כז,", "יב)", "והייתי", "בעיניו", "כמתעתע", "וכתיב", "התם", "(ירמיהו", "י,", "טו)", "הבל", "המה", "מעשה", "תעתועים"]
def paragraph20 : List String := ["ואמר", "רבי", "אלעזר", "כל", "המסתכל", "בערוה", "קשתו", "ננערת", "שנאמר", "(חבקוק", "ג,", "ט)", "עריה", "תעור", "קשתך"]

def words : List String := paragraph19 ++ paragraph20
inductive Warning where
  | distortingSpeech
  | lookingAtNakedness
def comparesToIdolatry : Warning → Bool
  | .distortingSpeech => true
  | .lookingAtNakedness => false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 3 = ["ואמר", "רבי", "אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 3).take 6 = ["כל", "המחליף", "בדבורו", "כאילו", "עובד", "ע\"ז"] ∧
     (words.drop 14).take 3 = ["והייתי", "בעיניו", "כמתעתע"] ∧
     (words.drop 22).take 4 = ["הבל", "המה", "מעשה", "תעתועים"]) ∧
    (comparesToIdolatry .distortingSpeech = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (x : Warning) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 29).take 5 = ["כל", "המסתכל", "בערוה", "קשתו", "ננערת"] ∧
     (words.drop 38).take 3 = ["עריה", "תעור", "קשתך"]) ∧
    (comparesToIdolatry x = false ↔ x = .lookingAtNakedness) := by
  refine ⟨by decide, ?_⟩
  cases x <;> simp [comparesToIdolatry]

end Talmud.ElazarPairedWarnings
