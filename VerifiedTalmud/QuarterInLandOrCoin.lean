import VerifiedTalmud.Catalog
/-! 5:7:6–7. A true flag means the claimant has produced proof. The rule places the burden on whoever seeks to take from another. Measure both against one valuation v in a common unit. This follows Rav’s statement that the two formulations do not differ. -/
namespace Talmud.QuarterInLandOrCoin
open Catalog

def paragraph6 : List String := ["חֵרֵשׁ", "רוֹמֵז", "וְנִרְמָז.", "הֵן", "אוֹמְרִים.", "בְּיָדֵינוּ", "לִיקַּח.", "וְהַלּוֹקֵחַ", "אוֹמֵר.", "לָאו.", "אָמַר", "רִבִּי", "יוֹסֵי.", "לְעוֹלָם", "הַשָּׂדֶה", "בְּחֶזְקַת", "הַבְּעָלִים.", "שֶׁהַמּוֹצִיא", "מֵחֲבֵירוֹ", "עָלָיו", "הָרְאָיָיה."]
def paragraph7 : List String := ["רַב", "אָמַר.", "אֲנָא", "הְוִינָא", "מִמִּינְיָינָא.", "וְלָאו", "שַׁנְיָיא", "הִיא.", "הוּא", "רְבִיעַ", "קַרְקַע", "הוּא", "רְבִיעַ", "מָעוֹת.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "קַרְקַע", "דֵּינָר", "אַגְרָמָא", "רְבִיעַ", "מָעוֹת", "סְרִימִיסִּין."]

def words : List String := paragraph6 ++ paragraph7
abbrev remains (proof : Bool) := !proof

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 21).take 2 = ["רַב", "אָמַר."]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 37).take 3 = ["יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 13).take 4 = ["לְעוֹלָם", "הַשָּׂדֶה", "בְּחֶזְקַת", "הַבְּעָלִים."] ∧
     (words.drop 17).take 4 = ["שֶׁהַמּוֹצִיא", "מֵחֲבֵירוֹ", "עָלָיו", "הָרְאָיָיה."]) ∧
    (remains p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (q m v : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 29).take 6 = ["הוּא", "רְבִיעַ", "קַרְקַע", "הוּא", "רְבִיעַ", "מָעוֹת."]) ∧
    (4*q = v → 4*m = v → q = m) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.QuarterInLandOrCoin
