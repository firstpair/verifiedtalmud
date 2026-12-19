import VerifiedTalmud.Catalog
/-! 44a:1–2. In Rav Aḥa bar Yaakov’s conversation with his son, model only whether the proposed blessing is redundant on the interlocutors’ stated grounds. This records a historical comparison without adopting a ranking of people. A separate teaching links the dye to the ḥilazon. For its reported seventy-year interval, count full cycles from one appearance. No biological or market estimate is inferred. -/
namespace Talmud.ReportedBlessingAndBlueDye
open Catalog

def paragraph1 : List String := ["זיל", "טפי"]
def paragraph2 : List String := ["ת\"ר", "חלזון", "זהו", "גופו", "דומה", "לים", "וברייתו", "דומה", "לדג", "ועולה", "אחד", "לשבעים", "שנה", "ובדמו", "צובעין", "תכלת", "לפיכך", "דמיו", "יקרים"]

def words : List String := paragraph1 ++ paragraph2
def context43bp18 : List String := ["רב", "אחא", "בר", "יעקב", "שמעיה", "לבריה", "דהוה", "קא", "מברך", "שלא", "עשאני", "בור", "אמר", "ליה", "כולי", "האי", "נמי", "אמר", "ליה", "ואלא", "מאי", "מברך", "שלא", "עשאני", "עבד", "היינו", "אשה", "עבד"]
def distinctReasons (same : Bool) := !same
def appearances (years : Nat) := years / 70
def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((context43bp18.drop 0).take 4 = ["רב", "אחא", "בר", "יעקב"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 0).take 2 = ["זיל", "טפי"]) ∧
    (((context43bp18.drop 22).take 6 = ["שלא", "עשאני", "עבד", "היינו", "אשה", "עבד"]) ∧ (distinctReasons true = false ∧ distinctReasons false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (y n : Nat) :
    ((words.drop 3).take 5 = ["חלזון", "זהו", "גופו", "דומה", "לים"] ∧
     (words.drop 11).take 10 = ["ועולה", "אחד", "לשבעים", "שנה", "ובדמו", "צובעין", "תכלת", "לפיכך", "דמיו", "יקרים"]) ∧
    (appearances y = n ↔ 70*n ≤ y ∧ y < 70*(n+1)) := by
  refine ⟨by decide, ?_⟩
  unfold appearances; omega

end Talmud.ReportedBlessingAndBlueDye
