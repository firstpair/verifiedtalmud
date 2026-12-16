import VerifiedTalmud.Catalog
/-! 9:7:1. Take the column read with the first pair as input. Neither a fixed left nor a fixed right orientation is assumed. Exactly one column qualifies. In the second arrangement neither column qualifies, whichever side one starts reading from. The distinction concerns the two layouts described here. -/
namespace Talmud.TheSignaturesAcrossTwoColumns
open Catalog

def words : List String := ["משנה:", "שְׁנֵי", "גִיטִּין", "שֶׁכְּתָבָן", "זֶה", "בְצַד", "זֶה", "וּשְׁנֵי", "עֵדִים", "עִבְרִים", "בָּאִים", "מִתַּחַת", "זֶה", "לְתַחַת", "זֶה", "וּשְׁנַיִם", "עֵדִים", "יְוָונִים", "בָּאִים", "מִתַּחַת", "זֶה", "לְתַחַת", "זֶה.", "אֶת", "שֶׁהָעֵדִים", "הָרִאשׁוֹנִים", "נִקְרִין", "עִמּוֹ", "כָּשֵׁר.", "עֵד", "אֶחָד", "עִבְרִי", "וְעֵד", "אֶחָד", "יְוָונִי", "עֵד", "אֶחָד", "יְוָונִי", "וְעֵד", "אֶחָד", "עִבְרִי", "בָּאִין", "מִתַּחַת", "זֶה", "לְתַחַת", "זֶה", "שְׁנֵיהֶן", "פְּסוּלִין."]

inductive Column1061 where
  | left | right
  deriving DecidableEq
open Column1061
def accepted1061 (paired : Bool) (first c : Column1061) := paired && decide (first = c)

theorem textualCase (f : Column1061) :
    ((words.drop 7).take 16 = ["וּשְׁנֵי", "עֵדִים", "עִבְרִים", "בָּאִים", "מִתַּחַת", "זֶה", "לְתַחַת", "זֶה", "וּשְׁנַיִם", "עֵדִים", "יְוָונִים", "בָּאִים", "מִתַּחַת", "זֶה", "לְתַחַת", "זֶה."] ∧
     (words.drop 23).take 6 = ["אֶת", "שֶׁהָעֵדִים", "הָרִאשׁוֹנִים", "נִקְרִין", "עִמּוֹ", "כָּשֵׁר."]) ∧
    (accepted1061 true f left ≠ accepted1061 true f right ∧ accepted1061 true f f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f c : Column1061) :
    ((words.drop 29).take 12 = ["עֵד", "אֶחָד", "עִבְרִי", "וְעֵד", "אֶחָד", "יְוָונִי", "עֵד", "אֶחָד", "יְוָונִי", "וְעֵד", "אֶחָד", "עִבְרִי"] ∧
     (words.drop 46).take 2 = ["שְׁנֵיהֶן", "פְּסוּלִין."]) ∧
    (accepted1061 false f c = false) := by
  refine ⟨by decide, ?_⟩
  rfl

end Talmud.TheSignaturesAcrossTwoColumns
