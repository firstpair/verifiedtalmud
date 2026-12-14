import VerifiedTalmud.Catalog
/-! 5:7:2. The flag selects Hillel; the number counts weeks before the market price is set. Shmuel rules like Hillel, so even a short loan of wheat is forbidden. -/
namespace Talmud.WheatLoanUntilTheThreshingFloor
open Catalog

def words : List String := ["הלכה:", "לֹא", "יֹאמַר", "אָדָם", "לַחֲבֵירוֹ", "כול׳.", "תַּנֵּי.", "לֹא", "יֹאמַר", "אָדָם", "לַחֲבֵירוֹ.", "הַלְוֵינִי", "כוֹר", "חִטִּים", "וַאֲנִי", "נוֹתֵן", "לָךְ", "לַגּוֹרֶן.", "הָא", "עַד", "שְׁתַּיִם", "שָׁלֹשׁ", "שַׁבָּתוֹת", "מוּתָּר.", "וְהִלֵּל", "אוֹסֵר.", "שְׁמוּאֵל", "אָמַר.", "הֲלָכָה", "כְּהִלֵּל."]

abbrev permittedLoan (hillel : Bool) (weeks : Nat) : Bool := !hillel && decide (weeks ≤ 3)

def inPassage (p : Person) : Bool :=
  if p = «hillel» then decide ((words.drop 24).take 1 = ["וְהִלֵּל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 26).take 1 = ["שְׁמוּאֵל"]) else
  false

theorem textualCase  :
    (inPassage «hillel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 22).take 3 = ["שַׁבָּתוֹת", "מוּתָּר.", "וְהִלֵּל"]) ∧
    (permittedLoan false 2 = true ∧ permittedLoan true 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «hillel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 26).take 3 = ["שְׁמוּאֵל", "אָמַר.", "הֲלָכָה"]) ∧
    (permittedLoan true 3 = false ∧ permittedLoan true 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WheatLoanUntilTheThreshingFloor
