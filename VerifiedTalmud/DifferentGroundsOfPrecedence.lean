import VerifiedTalmud.Catalog
/-! 3:4:1. Model frequency and sanctity as separate ranking scales. A strict advantage on each side produces competing claims. The opening maxims alone give no tie breaker. Describe the historical mishna’s categories. Read the danger to both captives as qualifying release from captivity, leaving the other three comparisons fixed. -/
namespace Talmud.DifferentGroundsOfPrecedence
open Catalog

def words : List String := ["משנה:", "כָּל", "הַתָּדִיר", "מֵחֲבֵירוֹ", "קוֹדֵם", "אֶת", "חֲבֵירוֹ.", "וְכָל", "הַמְקוּדָּשׁ", "מֵחֲבֵירוֹ", "קוֹדֵם", "אֶת", "חֲבֵירוֹ.", "פַּר", "הַמָּשִׁיחַ", "וּפַר", "הָעֵדָה", "עוֹמְדִין", "פַּר", "הַמָּשִׁיחַ", "קוֹדֵם", "לְפַר", "הָעֵדָה", "בְּכָל", "מַעֲשָׂיו:", "הָאִישׁ", "קוֹדֵם", "לָאִשָּׁה", "לְהַחֲיוֹת", "וּלְהָשִׁיב", "אֲבֵדָה", "וְהָאִשָּׁה", "קוֹדֶמֶת", "לָאִישׁ", "לִכְסוּת", "וּלְהוֹצִיאָהּ", "מִבֵּית", "הַשֶּׁבִי.", "בִּזְמַן", "שֶׁשְּׁנֵיהֶם", "עוֹמְדִים", "לְקַלְקָלָה", "הָאִישׁ", "קוֹדֵם", "לָאִשָּׁה:"]

abbrev priority1064 (freqA freqB holyA holyB : Nat) := freqB < freqA ∨ holyB < holyA
inductive Need1064 where
  | life | lost | clothing | release
  deriving DecidableEq
open Need1064
def manFirst1064 (bothAtRisk : Bool) : Need1064 → Bool
  | life | lost => true
  | clothing => false
  | release => bothAtRisk

theorem textualCase (a b c d : Nat) :
    ((words.drop 1).take 6 = ["כָּל", "הַתָּדִיר", "מֵחֲבֵירוֹ", "קוֹדֵם", "אֶת", "חֲבֵירוֹ."] ∧
     (words.drop 7).take 6 = ["וְכָל", "הַמְקוּדָּשׁ", "מֵחֲבֵירוֹ", "קוֹדֵם", "אֶת", "חֲבֵירוֹ."]) ∧
    (priority1064 a b c d ∧ priority1064 b a d c ↔ (b < a ∧ c < d) ∨ (a < b ∧ d < c)) := by
  refine ⟨by decide, ?_⟩
  unfold priority1064
  omega

theorem consequence (n : Need1064) :
    ((words.drop 25).take 6 = ["הָאִישׁ", "קוֹדֵם", "לָאִשָּׁה", "לְהַחֲיוֹת", "וּלְהָשִׁיב", "אֲבֵדָה"] ∧
     (words.drop 31).take 7 = ["וְהָאִשָּׁה", "קוֹדֶמֶת", "לָאִישׁ", "לִכְסוּת", "וּלְהוֹצִיאָהּ", "מִבֵּית", "הַשֶּׁבִי."] ∧
     (words.drop 38).take 7 = ["בִּזְמַן", "שֶׁשְּׁנֵיהֶם", "עוֹמְדִים", "לְקַלְקָלָה", "הָאִישׁ", "קוֹדֵם", "לָאִשָּׁה:"]) ∧
    (manFirst1064 true n ≠ manFirst1064 false n ↔ n = release) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.DifferentGroundsOfPrecedence
