import VerifiedTalmud.Catalog
/-! 13a:15. Rava’s penalty requires processing even though the Levite received raw produce. Each listed form requires a different output, so the finished product identifies its input among the three examples. Rabbi Abbahu reports Reish Lakish’s rule that naming the tithe already creates the obligation. Under Rava’s explanation and the continuation, full discharge also requires the processed form before separation for the priest. -/
namespace Talmud.ProcessingTheLevitesEarlyTithe
open Catalog

def words : List String := ["תניא", "נמי", "הכי", "בן", "לוי", "שנתנו", "לו", "שבלין", "במעשרותיו", "עושה", "אותן", "גורן", "ענבים", "עושה", "אותן", "יין", "זיתים", "עושה", "אותן", "שמן", "ומפריש", "עליהם", "תרומת", "מעשר", "ונותנן", "לכהן", "שכשם", "שתרומה", "גדולה", "אינה", "ניטלת"]
def context13ap14 : List String := ["כותש", "למה", "לי", "לימא", "ליה", "כי", "היכי", "דיהבו", "לי", "הכי", "יהיבנא", "לך", "אמר", "רבא", "קנסא"]
def context13ap12 : List String := ["וכדר'", "אבהו", "א\"ר", "שמעון", "בן", "לקיש", "דאמר", "רבי", "אבהו", "אמר", "רבי", "שמעון", "בן", "לקיש", "מעשר", "ראשון", "שהקדימו", "בשבלין"]
def context13ap13 : List String := ["שמו", "טובלו", "לתרומת", "מעשר"]
def context13bp1 : List String := ["אלא", "מן", "הגורן", "ומן", "היקב", "כך", "תרומת", "מעשר", "אינה", "ניטלת", "אלא", "מן", "הגורן", "ומן", "היקב"]


inductive Raw where
  | ears | grapes | olives
  deriving DecidableEq
inductive Finished where
  | grain | wine | oil
  deriving DecidableEq
def make : Raw → Finished
  | .ears => .grain
  | .grapes => .wine
  | .olives => .oil
def outstanding (designated processed separated : Bool) := designated && !(processed && separated)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context13ap14.drop 12).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context13ap12.drop 9).take 5 = ["אמר", "רבי", "שמעון", "בן", "לקיש"]) else
  if p = «rabbi-abahu» then decide ((context13ap12.drop 6).take 3 = ["דאמר", "רבי", "אבהו"]) else
  false

theorem kinds (a b : Raw) :
    (inPassage «rava» = true ∧
     (words.drop 7).take 13 = ["שבלין", "במעשרותיו", "עושה", "אותן", "גורן", "ענבים", "עושה", "אותן", "יין", "זיתים", "עושה", "אותן", "שמן"]) ∧
    (make a = make b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem timing (done givenAway : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rava» = true ∧
     (context13ap13.drop 0).take 4 = ["שמו", "טובלו", "לתרומת", "מעשר"] ∧
     (context13bp1.drop 5).take 10 = ["כך", "תרומת", "מעשר", "אינה", "ניטלת", "אלא", "מן", "הגורן", "ומן", "היקב"] ∧
     (words.drop 20).take 11 = ["ומפריש", "עליהם", "תרומת", "מעשר", "ונותנן", "לכהן", "שכשם", "שתרומה", "גדולה", "אינה", "ניטלת"]) ∧
    (outstanding true done givenAway = false ↔ done = true ∧ givenAway = true) := by
  refine ⟨by decide, ?_⟩
  cases done <;> cases givenAway <;> decide

end Talmud.ProcessingTheLevitesEarlyTithe
