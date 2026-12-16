import VerifiedTalmud.Catalog
/-! 1:1:15. Use handbreadths for three and four, cubits for ten. The majority flag ranges over the two strict comparisons only. The final Hebrew clause extends beyond the aligned English. Compare the positions opposite the standing and open parts. -/
namespace Talmud.KilayimAndTheWideOpening
open Catalog

def words : List String := ["נִמְצֵאתָ", "אוֹמֵר", "לְעִנְיַין", "כִּלָאַיִם.", "כָּל", "הַפָּחוּת", "מִשְּׁלֹשָׁה", "כְסָתוּם.", "מִשְּׁלֹשָׁה", "וְעַד", "אַרְבָּעָה.", "אִם", "הָעוֹמֵד", "רָבָה", "עַל", "הַפָּרוּץ", "מוּתָּר.", "וְאִם", "הַפָּרוּץ", "רָבָה", "עַל", "הָעוֹמֵד", "אָסוּר.", "מֵאַרְבָּעָה", "וְעַד", "עֶשֶׂר.", "אִם", "הָעוֹמֵד", "רָבָה", "עַל", "הַפָּרוּץ", "מוּתָּר.", "וְאִם", "הַפָּרוּץ", "רָבָה", "עַל", "הָעוֹמֵד.", "כְּנֶגֶד", "הָעוֹמֵד", "מוּתָּר.", "כְּנֶגֶד", "הַפָּרוּץ", "אָסוּר.", "יוֹתֵר", "מֵעֶשֶׂר.", "אַף", "עַל", "פִּי", "שֶׁהָעוֹמֵד", "רָבָה", "עַל", "הַפָּרוּץ.", "כְּנֶגֶד", "הָעוֹמֵד", "מוּתָּר.", "כְּנֶגֶד", "הַפָּרוּץ", "אָסוּר."]

inductive Span1214 where
  | belowThree | threeToFour | fourToTen | overTen
  deriving DecidableEq
open Span1214
abbrev permitted1214 (width : Span1214) (standingMajority oppositeStanding : Bool) := match width with
  | belowThree => true
  | threeToFour => standingMajority
  | fourToTen => standingMajority || oppositeStanding
  | overTen => oppositeStanding

theorem textualCase (s p : Bool) :
    ((words.drop 4).take 19 = ["כָּל", "הַפָּחוּת", "מִשְּׁלֹשָׁה", "כְסָתוּם.", "מִשְּׁלֹשָׁה", "וְעַד", "אַרְבָּעָה.", "אִם", "הָעוֹמֵד", "רָבָה", "עַל", "הַפָּרוּץ", "מוּתָּר.", "וְאִם", "הַפָּרוּץ", "רָבָה", "עַל", "הָעוֹמֵד", "אָסוּר."]) ∧
    (permitted1214 belowThree s p ≠ permitted1214 threeToFour s p ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

theorem consequence (p : Bool) :
    ((words.drop 23).take 9 = ["מֵאַרְבָּעָה", "וְעַד", "עֶשֶׂר.", "אִם", "הָעוֹמֵד", "רָבָה", "עַל", "הַפָּרוּץ", "מוּתָּר."] ∧
     (words.drop 43).take 15 = ["יוֹתֵר", "מֵעֶשֶׂר.", "אַף", "עַל", "פִּי", "שֶׁהָעוֹמֵד", "רָבָה", "עַל", "הַפָּרוּץ.", "כְּנֶגֶד", "הָעוֹמֵד", "מוּתָּר.", "כְּנֶגֶד", "הַפָּרוּץ", "אָסוּר."]) ∧
    (permitted1214 fourToTen true p ≠ permitted1214 overTen true p ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.KilayimAndTheWideOpening
