import VerifiedTalmud.Catalog
/-! 69b:3. Consider the two exclusion flags without asserting that absence of both establishes eligibility. Treat each ground as independently sufficient within Rabbi Shimon’s analogy. -/
namespace Talmud.ShimiAnalogyDomain
open Catalog

def words : List String := ["רב", "שימי", "בר", "אשי", "אמר", "לעולם", "כדקאמרת", "מעיקרא", "ודקא", "קשיא", "לך", "אין", "ממירין", "הא", "מני", "רבי", "שמעון", "היא", "דמקיש", "תמורה", "למעשר", "מה", "מעשר", "אינו", "נוהג", "באברים", "ועוברים", "אף", "תמורה", "אינה", "נוהגת", "באברים", "ועוברים"]

abbrev exclusion (limb fetus : Bool) := limb = true ∨ fetus = true

def inPassage (p : Person) : Bool :=
  if p = «rav-shimi-b-ashi» then decide ((words.drop 1).take 1 = ["שימי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 16).take 1 = ["שמעון"]) else
  false

theorem textualCase (l f : Bool) :
    (inPassage «rav-shimi-b-ashi» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 18).take 3 = ["דמקיש", "תמורה", "למעשר"] ∧
     (words.drop 21).take 6 = ["מה", "מעשר", "אינו", "נוהג", "באברים", "ועוברים"]) ∧
    ((exclusion l f ∧ ¬ (l = true)) ↔ l = false ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases f <;> decide

theorem consequence (l f : Bool) :
    (inPassage «rav-shimi-b-ashi» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 27).take 6 = ["אף", "תמורה", "אינה", "נוהגת", "באברים", "ועוברים"]) ∧
    (exclusion l f ↔ exclusion f l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases f <;> decide

end Talmud.ShimiAnalogyDomain
