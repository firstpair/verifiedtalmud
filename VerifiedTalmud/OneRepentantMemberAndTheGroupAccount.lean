import VerifiedTalmud.Catalog
/-! 10:1:6. Use disjoint shares of a common sum. Compare the stated personal and representative roles for one repentant member. The representative amount coincides with his personal amount only when the remaining shares total zero. -/
namespace Talmud.OneRepentantMemberAndTheGroupAccount
open Catalog

def words : List String := ["הַגַּנָּבִים", "שֶׁבָּאוּ", "בַּמַּחְתֶּרֶת", "וְעָשׂוּ", "תְשׁוּבָה", "חַיָיבִין", "לְהַחֲזִיר.", "עָשָׂה", "אֶחָד", "מֵהֶן", "תְּשׁוּבָה", "חַיָיב", "לְהַחֲזִיר", "אֶת", "שֶלּוֹ.", "וְאִם", "הָיָה", "מוֹצִיא", "וְנוֹתֵן", "לָהֶן", "הוּא", "מְשַׁלֵּם", "עַל", "יְדֵי", "כוּלָּן."]

abbrev restore70 (agent : Bool) (own others : Nat) := if agent then own + others else own

theorem textualCase (a b : Nat) :
    ((words.drop 7).take 8 = ["עָשָׂה", "אֶחָד", "מֵהֶן", "תְּשׁוּבָה", "חַיָיב", "לְהַחֲזִיר", "אֶת", "שֶלּוֹ."] ∧
     (words.drop 15).take 10 = ["וְאִם", "הָיָה", "מוֹצִיא", "וְנוֹתֵן", "לָהֶן", "הוּא", "מְשַׁלֵּם", "עַל", "יְדֵי", "כוּלָּן."]) ∧
    (restore70 true a b - restore70 false a b = b) := by
  refine ⟨by decide, ?_⟩
  simp [restore70]

theorem consequence (a b : Nat) :
    ((words.drop 0).take 7 = ["הַגַּנָּבִים", "שֶׁבָּאוּ", "בַּמַּחְתֶּרֶת", "וְעָשׂוּ", "תְשׁוּבָה", "חַיָיבִין", "לְהַחֲזִיר."] ∧
     (words.drop 20).take 5 = ["הוּא", "מְשַׁלֵּם", "עַל", "יְדֵי", "כוּלָּן."]) ∧
    (restore70 true a b = restore70 false a b ↔ b = 0) := by
  refine ⟨by decide, ?_⟩
  simp [restore70]

end Talmud.OneRepentantMemberAndTheGroupAccount
