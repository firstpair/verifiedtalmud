import VerifiedTalmud.Catalog
/-! 36b:2. Rav Ashi reads the terms as actual weather. This predicate describes the occasion for protection. True denotes Nisan and false Tishrei. Each permits both weather scenarios with honey present. -/
namespace Talmud.AshiReadsWeatherAtTheHive
open Catalog

def words : List String := ["רב", "אשי", "אמר", "מי", "קתני", "בימות", "החמה", "ובימות", "הגשמים", "בחמה", "מפני", "החמה", "ובגשמים", "מפני", "הגשמים", "קתני", "ביומי", "ניסן", "וביומי", "תשרי", "דאיכא", "חמה", "ואיכא", "גשמים", "ואיכא", "דבש:"]

abbrev occasion (_nisan sun rain honey : Bool) := honey && (sun || rain)

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (m s r : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 9).take 6 = ["בחמה", "מפני", "החמה", "ובגשמים", "מפני", "הגשמים"]) ∧
    (occasion m s r true = (s || r)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> cases r <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 16).take 10 = ["ביומי", "ניסן", "וביומי", "תשרי", "דאיכא", "חמה", "ואיכא", "גשמים", "ואיכא", "דבש:"]) ∧
    (occasion m true false true = true ∧ occasion m false true true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.AshiReadsWeatherAtTheHive
