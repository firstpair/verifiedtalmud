import VerifiedTalmud.Catalog
/-! 1:7:1–2. When found alone, writing is consistent with a later decision against delivery. Across the five cases the finder therefore withholds the instrument. Read the paired documents as a divorce deed found with the ketubah. In this comparison the added evidence changes the result. This tests the reported exception without extending it to other documents. -/
namespace Talmud.FoundDivorceDeedWithKetubah
open Catalog

def paragraph1 : List String := ["משנה:", "מָצָא", "גִיטֵּי", "נָשִׁים", "וְשִׁיחֲרוּרֵי", "עֲבָדִים", "דִּיַיתֵיקֵי", "מַתָּנָה", "וְשׁוֹבְרִין", "הֲרֵי", "זֶה", "לֹא", "יַחֲזִיר", "שֶׁאֲנִי", "אוֹמֵר", "כְּתוּבִין", "הָיוּ", "וְנִמְלַךְ", "עֲלֵיהֶם", "שֶׁלֹּא", "לִתְּנָן."]
def paragraph2 : List String := ["הלכה:", "מָצָא", "גִיטֵּי", "נָשִׁים", "כול׳.", "תַּנֵּי.", "מָצָא", "גִיטִּין", "וּכְתוּבּוֹת", "הֲרֵי", "זֶה", "יַחֲזִיר.", "וּכְתוּבָּה", "לֹא", "הִיא", "חֲזָקָה."]

def words : List String := paragraph1 ++ paragraph2
inductive Found where
  | divorce | freedom | testament | gift | receipt
  deriving DecidableEq
def giveBack (d : Found) (withKetubah : Bool) := d == .divorce && withKetubah

theorem textualCase (d : Found) :
    ((words.drop 1).take 8 = ["מָצָא", "גִיטֵּי", "נָשִׁים", "וְשִׁיחֲרוּרֵי", "עֲבָדִים", "דִּיַיתֵיקֵי", "מַתָּנָה", "וְשׁוֹבְרִין"] ∧
     (words.drop 9).take 4 = ["הֲרֵי", "זֶה", "לֹא", "יַחֲזִיר"]) ∧
    (giveBack d false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (k : Bool) :
    ((words.drop 27).take 6 = ["מָצָא", "גִיטִּין", "וּכְתוּבּוֹת", "הֲרֵי", "זֶה", "יַחֲזִיר."] ∧
     (words.drop 33).take 4 = ["וּכְתוּבָּה", "לֹא", "הִיא", "חֲזָקָה."]) ∧
    (giveBack .divorce k ≠ giveBack .divorce false ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.FoundDivorceDeedWithKetubah
