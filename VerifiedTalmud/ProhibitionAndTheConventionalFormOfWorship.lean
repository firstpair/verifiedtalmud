import VerifiedTalmud.Catalog
/-! 7:9:1. Take embracing as a representative gesture. These three enter the prohibition clauses, outside the final two statements identifying a customary form of worship. Limit the domain to these five samples. The predicate marks the explicit final formula and does not exhaust every act of worship in the paragraph. -/
namespace Talmud.ProhibitionAndTheConventionalFormOfWorship
open Catalog

def words : List String := ["משנה:", "הָעוֹבֵד", "עֲבוֹדָה", "זָרָה", "אֶחָד", "הָעוֹבֵד", "וְאֶחָד", "הַזּוֹבֵחַ", "וְאֶחָד", "הַמְקַטֵּר", "וְאֶחָד", "הַמְנַסֵּךְ", "וְאֶחָד", "הַמִּשְׁתַּחֲוֶה", "וְהַמְקַבְּלוֹ", "עָלָיו", "לֶאֱלוֹהַּ", "וְהָאוֹמֵר", "לוֹ", "אֵלִי", "אַתָּה.", "אֲבָל", "הַמְגַפֵּף", "וְהַמְנַשֵּׁק", "וְהַמְכַבֵּד", "וְהַמַּרְבִּיץ", "הַמַּרְחִיץ", "הַסָּךְ", "הַמַּלְבִּישׁ", "וְהַמַּנְעִיל", "עוֹבֵר", "בְּלֹא", "תַעֲשֶׂה.", "הַנּוֹדֵר", "בִּשְׁמוֹ", "וְהַמְקַיֵּם", "בִּשְׁמוֹ", "עוֹבֵר", "בְּלֹא", "תַעֲשֶׂה.", "הַפּוֹעֵר", "עַצְמוֹ", "לְבַעַל", "פְּעוֹר", "זוֹ", "הִיא", "עֲבוֹדָתוֹ.", "הַזּוֹרֵק", "אֶבֶן", "לְמַרְקוּלִיס", "זוֹ", "הִיא", "עֲבוֹדָתוֹ:"]

inductive Act1171 where
  | embrace | vow | swear | peor | mercury
  deriving DecidableEq
open Act1171
def customary1171 : Act1171 → Bool
  | peor | mercury => true
  | _ => false

theorem textualCase  :
    ((words.drop 21).take 12 = ["אֲבָל", "הַמְגַפֵּף", "וְהַמְנַשֵּׁק", "וְהַמְכַבֵּד", "וְהַמַּרְבִּיץ", "הַמַּרְחִיץ", "הַסָּךְ", "הַמַּלְבִּישׁ", "וְהַמַּנְעִיל", "עוֹבֵר", "בְּלֹא", "תַעֲשֶׂה."] ∧
     (words.drop 33).take 7 = ["הַנּוֹדֵר", "בִּשְׁמוֹ", "וְהַמְקַיֵּם", "בִּשְׁמוֹ", "עוֹבֵר", "בְּלֹא", "תַעֲשֶׂה."]) ∧
    (customary1171 vow = customary1171 embrace ∧ customary1171 swear = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Act1171) :
    ((words.drop 40).take 13 = ["הַפּוֹעֵר", "עַצְמוֹ", "לְבַעַל", "פְּעוֹר", "זוֹ", "הִיא", "עֲבוֹדָתוֹ.", "הַזּוֹרֵק", "אֶבֶן", "לְמַרְקוּלִיס", "זוֹ", "הִיא", "עֲבוֹדָתוֹ:"]) ∧
    (customary1171 a = true ↔ a = peor ∨ a = mercury) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ProhibitionAndTheConventionalFormOfWorship
