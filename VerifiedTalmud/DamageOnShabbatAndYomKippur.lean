import VerifiedTalmud.Catalog
/-! 29a:11. One who damages his fellow's property while desecrating Shabbat is liable to death and exempt from payment. The first flag is Shabbat; the second Yom Kippur. Yom Kippur too: one is liable with his life and exempt from payment; on an ordinary day he pays. -/
namespace Talmud.DamageOnShabbatAndYomKippur
open Catalog

def words : List String := ["מה", "שבת", "מתחייב", "בנפשו", "ופטור", "מן", "התשלומין", "אף", "יום", "הכפורים", "מתחייב", "בנפשו", "ופטור", "מתשלומין"]

abbrev paysDamages (shabbat yomKippur : Bool) : Bool := !(shabbat || yomKippur)

theorem textualCase (y : Bool) :
    ((words.drop 0).take 7 = ["מה", "שבת", "מתחייב", "בנפשו", "ופטור", "מן", "התשלומין"]) ∧
    (paysDamages true y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (s : Bool) :
    ((words.drop 7).take 5 = ["אף", "יום", "הכפורים", "מתחייב", "בנפשו"]) ∧
    (paysDamages s true = false ∧ paysDamages false false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.DamageOnShabbatAndYomKippur
