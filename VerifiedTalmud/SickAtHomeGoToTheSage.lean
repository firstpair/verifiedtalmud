import VerifiedTalmud.Catalog
/-! 116a:15. The first flag marks a sick person at home, the second a sage to go to. Whoever has one should ask the sage to pray for mercy. “The wrath of a king is as messengers of death, but a wise man will pacify it”: the first flag marks the wrath, the second the sage who pacifies it. -/
namespace Talmud.SickAtHomeGoToTheSage
open Catalog

def words : List String := ["דרש", "ר'", "פנחס", "בר", "חמא", "כל", "שיש", "לו", "חולה", "בתוך", "ביתו", "ילך", "אצל", "חכם", "ויבקש", "עליו", "רחמים", "שנא'", "(משלי", "טז,", "יד)", "חמת", "מלך", "מלאכי", "מות", "ואיש", "חכם", "יכפרנה:"]

abbrev shouldGo (sickAtHome sageNearby : Bool) : Bool := sickAtHome && sageNearby
abbrev appeased (wrath sage : Bool) : Bool := wrath && sage

def inPassage (p : Person) : Bool :=
  if p = «rabbi-pinehas-b-hama» then decide ((words.drop 1).take 4 = ["ר'", "פנחס", "בר", "חמא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-pinehas-b-hama» = true ∧
     (words.drop 5).take 12 = ["כל", "שיש", "לו", "חולה", "בתוך", "ביתו", "ילך", "אצל", "חכם", "ויבקש", "עליו", "רחמים"]) ∧
    (shouldGo true true = true ∧ shouldGo false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-pinehas-b-hama» = true ∧
     (words.drop 21).take 6 = ["חמת", "מלך", "מלאכי", "מות", "ואיש", "חכם"]) ∧
    (appeased true true = true ∧ appeased w false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.SickAtHomeGoToTheSage
