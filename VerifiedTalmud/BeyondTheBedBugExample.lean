import VerifiedTalmud.Catalog
/-! 8:1:17. The example is the taste named in paragraph 1. Test this particular ground for expelling the mouthful independently of other grounds in the Mishnah. Hold the named example fixed while allowing the response of fear to vary by person. -/
namespace Talmud.BeyondTheBedBugExample
open Catalog

def words : List String := ["וְלֹא", "סוֹף", "דָּבָר", "פִּישְׁפֵּשׁ", "אֶלָּא", "כָּל", "דָּבָר", "שֶׁנַּפְשׁוֹ", "שֶׁל", "אָדָם", "חַתָּה", "מִמֶּנּוּ."]

abbrev covered1837 (namedCase feared : Bool) := namedCase || feared

theorem textualCase (e f : Bool) :
    ((words.drop 0).take 12 = ["וְלֹא", "סוֹף", "דָּבָר", "פִּישְׁפֵּשׁ", "אֶלָּא", "כָּל", "דָּבָר", "שֶׁנַּפְשׁוֹ", "שֶׁל", "אָדָם", "חַתָּה", "מִמֶּנּוּ."]) ∧
    ((covered1837 e f = true ∧ e = false) ↔ e = false ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases f <;> decide

theorem consequence (e a b : Bool) :
    ((words.drop 5).take 7 = ["כָּל", "דָּבָר", "שֶׁנַּפְשׁוֹ", "שֶׁל", "אָדָם", "חַתָּה", "מִמֶּנּוּ."]) ∧
    (covered1837 e a ≠ covered1837 e b ↔ e = false ∧ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases a <;> cases b <;> decide

end Talmud.BeyondTheBedBugExample
