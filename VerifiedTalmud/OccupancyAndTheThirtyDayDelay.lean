import VerifiedTalmud.Catalog
/-! 6:2:4. Count completed days. Compare the routine official with the nonroutine lodging case. Thirty completed days ends the initial difference. This reading contrasts entry by permission with unauthorized lodging. The latter never imposes the restriction. The contrast begins when the former reaches the threshold. -/
namespace Talmud.OccupancyAndTheThirtyDayDelay
open Catalog

def words : List String := ["גֵּר", "תּוֹשָׁב", "וְעֶבֶד", "תּוֹשָׁב", "מְשׁוּמָּד", "בְּגִילּוּי", "פָנִים", "הַרֵי", "הוּא", "כְגוֹי", "לְכָל", "דָּבָר.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "הַקְּוֶסְטוֹר", "אֹסֵר", "מִיַּד", "וְאַכְסַנְיַיא", "לְאַחַר", "שְׁלֹשִׁים.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "הַקְּוֶסְטוֹר", "אוֹסֵר", "לְאַחַר", "שְׁלֹשִׁים", "וְאַכְסַנְיַיא", "אֵינָהּ", "אוֹסֶרֶת", "לְעוֹלָם.", "מָאן", "דָּמַר.", "הַקְּוֶסְטוֹר", "אוֹסֵר", "מִיַּד.", "בְּרָגִיל.", "וְאַכְסַנְיַיא", "לְאַחַר", "שְׁלֹשִׁים.", "בְּשֶׁאֵינוֹ", "רָגִיל.", "וּמָאן", "דָּמַר.", "הַקְּוֶסְטוֹר", "אוֹסֵר", "לְאַחַר", "שְׁלֹשִׁים.", "בְּאִילֵּין", "דְּעַיְילִין", "בִּרְשׁוּת.", "וְאַכְסַנְיַיא", "אֵינָהּ", "אוֹסֶרֶת", "לְעוֹלָם.", "בְּאִילֵּין", "דְּעַיְילִין", "דְּלָא", "בִרְשׁוּת."]

inductive Delay1047 where
  | immediate | afterThirty | never
  deriving DecidableEq
open Delay1047
def bars1047 : Delay1047 → Nat → Prop
  | immediate, _ => True
  | afterThirty, days => 30 ≤ days
  | never, _ => False

theorem textualCase (d : Nat) :
    ((words.drop 34).take 4 = ["הַקְּוֶסְטוֹר", "אוֹסֵר", "מִיַּד.", "בְּרָגִיל."] ∧
     (words.drop 38).take 5 = ["וְאַכְסַנְיַיא", "לְאַחַר", "שְׁלֹשִׁים.", "בְּשֶׁאֵינוֹ", "רָגִיל."]) ∧
    (bars1047 immediate d ∧ ¬ bars1047 afterThirty d ↔ d < 30) := by
  refine ⟨by decide, ?_⟩
  simp [bars1047] <;> omega

theorem consequence (d : Nat) :
    ((words.drop 45).take 7 = ["הַקְּוֶסְטוֹר", "אוֹסֵר", "לְאַחַר", "שְׁלֹשִׁים.", "בְּאִילֵּין", "דְּעַיְילִין", "בִּרְשׁוּת."] ∧
     (words.drop 52).take 8 = ["וְאַכְסַנְיַיא", "אֵינָהּ", "אוֹסֶרֶת", "לְעוֹלָם.", "בְּאִילֵּין", "דְּעַיְילִין", "דְּלָא", "בִרְשׁוּת."]) ∧
    (bars1047 afterThirty d ∧ ¬ bars1047 never d ↔ 30 ≤ d) := by
  refine ⟨by decide, ?_⟩
  simp [bars1047]

end Talmud.OccupancyAndTheThirtyDayDelay
