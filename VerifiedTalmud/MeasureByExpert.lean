import VerifiedTalmud.Catalog
/-! 5:4:1–2. Expert. Not heeded. -/
namespace Talmud.MeasureByExpert
open Catalog

def paragraph1 : List String := ["משנה:", "אֵין", "מוֹדְדִין", "אֶלָּא", "מִן", "הַמּוּמְחֶה.", "רִיבָּה", "לְמָקוֹם", "אֶחָד", "וּמִיעֵט", "לְמָקוֹם", "אַחֵר", "שׁוֹמְעִים", "לַמַּרִבֶּה.", "אֲפִילּוּ", "עֶבֶד", "אֲפִילּוּ", "שִׁפְחָה", "נֶאֱמָנִין", "לוֹמַר", "עַד", "כָּאן", "תְּחוּם", "שַׁבָּת", "שֶׁלֹּא", "אָמְרוּ", "חֲכָמִים", "בַּדָּבָר", "לְהַחְמִיר", "אֶלָּא", "לְהָקֵל:"]
def paragraph2 : List String := ["הלכה:", "פיס׳.", "אֵין", "מוֹדְדִין", "אֶלָּא", "מִן", "הַמּוּמְחֶה", "כול׳.", "הַהֶדְיוֹט", "שֶׁרִיבָה", "אֵין", "שׁוֹמְעִין", "לוֹ."]

def words : List String := paragraph1 ++ paragraph2
abbrev trusted5390 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 5 = ["אֵין", "מוֹדְדִין", "אֶלָּא", "מִן", "הַמּוּמְחֶה."]) ∧
    (trusted5390 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 39).take 5 = ["הַהֶדְיוֹט", "שֶׁרִיבָה", "אֵין", "שׁוֹמְעִין", "לוֹ."]) ∧
    (trusted5390 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MeasureByExpert
