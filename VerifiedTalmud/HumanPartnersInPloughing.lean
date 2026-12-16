import VerifiedTalmud.Catalog
/-! 8:4:8. In a two-member team record presence of ox and donkey. The cited pair contains both. With a human filling one place exactly one of the two animals is present. Both arrangements avoid this prohibition. -/
namespace Talmud.HumanPartnersInPloughing
open Catalog

def words : List String := ["וְאָדָם", "מוּתָּר", "בְּכוּלָּן", "לַחֲרוֹשׁ", "וְלִמְשׁוֹךְ.", "כְּתִיב", "לֹא", "תַחֲרוֹשׁ", "בְּשׁוֹר", "וּבַחֲמוֹר", "יַחְדָּיו.", "בְּשׁוֹר", "וּבַחֲמוֹר", "אֵין", "אַתְּ", "חוֹרֵשׁ", "אֲבָל", "חוֹרֵשׁ", "אַתְּ", "בְּשׁוֹר", "עִם", "אָדָם", "בַּחֲמוֹר", "עִם", "אָדָם."]

abbrev barred388 (ox donkey : Bool) := ox && donkey

theorem textualCase  :
    ((words.drop 6).take 5 = ["לֹא", "תַחֲרוֹשׁ", "בְּשׁוֹר", "וּבַחֲמוֹר", "יַחְדָּיו."]) ∧
    (barred388 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    ((words.drop 16).take 9 = ["אֲבָל", "חוֹרֵשׁ", "אַתְּ", "בְּשׁוֹר", "עִם", "אָדָם", "בַּחֲמוֹר", "עִם", "אָדָם."]) ∧
    (barred388 a (!a) = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.HumanPartnersInPloughing
