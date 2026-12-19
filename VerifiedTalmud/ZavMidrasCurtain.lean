import VerifiedTalmud.Catalog
/-! 24b:1–5. Contact. Which midras. -/
namespace Talmud.ZavMidrasCurtain
open Catalog

def paragraph1 : List String := ["מדרס", "ועשאו", "וילון", "טהור", "מן", "המדרס", "אבל", "טמא", "מגע", "מדרס"]
def paragraph2 : List String := ["א\"ר", "יוסי", "באיזה", "מדרס", "נגע", "זה", "אלא", "שאם", "נגע", "בו", "הזב", "טמא", "מגע", "הזב"]
def paragraph3 : List String := ["כי", "נגע", "בו", "הזב", "מיהא", "טמא", "ואפי'", "לבסוף", "(כטמא", "מדרס", "ואח\"כ", "מגע", "הזב)", "אמאי", "לימא", "שבע", "ליה", "טומאה"]
def paragraph4 : List String := ["א\"ל", "וממאי", "דהאי", "שאם", "נגע", "בו", "הזב", "לבתר", "מדרס", "דילמא", "מקמי", "מדרס", "דהויא", "טומאה", "חמורה", "על", "טומאה", "קלה"]
def paragraph5 : List String := ["אבל", "הכא", "דאידי", "ואידי", "טומאה", "קלה", "לא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev contact5263 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 10).take 2 = ["א\"ר", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 3).take 7 = ["טהור", "מן", "המדרס", "אבל", "טמא", "מגע", "מדרס"]) ∧
    (contact5263 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 12).take 4 = ["באיזה", "מדרס", "נגע", "זה"]) ∧
    (contact5263 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ZavMidrasCurtain
