import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 8:3:15. Aligning the one-year and two-year clauses in their textual order, Rav Huna and Rabbi Yoḥanan assign different practices to both slots. The only practice shared by the two sequences is training. It appears in Rav Huna’s second clause and Rabbi Yoḥanan’s first. -/
namespace Talmud.TrainingBeforeTheFast
open Catalog

def words : List String := ["תִּינוֹקוֹת", "אֵין", "מְעַנִּין", "אוֹתָן", "בְּיוֹם", "הַכִּיפּוּרִים.", "רַב", "חוּנָה", "פָתַר", "מַתְנִיתָה.", "תִּינוֹקוֹת", "אֵין", "מְעַנִּין", "אוֹתָן", "בְּיוֹם", "הַכִּיפּוּרִים.", "וְלֹא", "מְחַנְּכִין", "אוֹתָן", "קוֹדֶם", "לְשָׁנָה.", "קוֹדֶם", "לִשְׁנָתַיִם", "מְחַנְּכִין.", "רִבִּי", "יוֹחָנָן", "פָתַר", "מַתְנִיתָה.", "תִּינוֹקוֹת", "אֵין", "מְעַנִּין", "אוֹתָן", "בְּיוֹם", "הַכִּיפּוּרִים.", "אֲבָל", "מְחַנְּכִין", "קוֹדֶם", "לְשָׁנָה.", "קוֹדֶם", "לִשְׁתַּיִם", "מַשְׁלִימִין.", "עַד", "אֵיכָן.", "רִבִּי", "אָחָא", "רִבִּי", "חִינְנָה", "רִבִּי", "יַעֲקֹב", "בַּר", "אִידִי", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "חֲלַפְתָּא.", "כְּבֶן", "תֵּשַׁע", "וּכְבֶן", "עֶשֶׂר."]

inductive Practice where | none | training | full deriving DecidableEq
def huna (second : Bool) : Practice := if second then .training else .none
def yohanan (second : Bool) : Practice := if second then .full else .training

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 24).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rav-huna» then decide ((words.drop 6).take 2 = ["רַב", "חוּנָה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-aha» then decide ((words.drop 43).take 2 = ["רִבִּי", "אָחָא"]) else
  if p = «hinena-yoma-training» then decide ((words.drop 45).take 2 = ["רִבִּי", "חִינְנָה"]) else
  if p = «rabbi-yaakov-b-idi» then decide ((words.drop 47).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אִידִי"]) else
  if p = «shimon-b-chalafta» then decide ((words.drop 52).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "חֲלַפְתָּא."]) else
  false

theorem textualCase (s : Bool) :
    (participant «rav-aha» = true ∧
     participant «hinena-yoma-training» = true ∧
     participant «rabbi-yaakov-b-idi» = true ∧
     participant «shimon-b-chalafta» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 16).take 8 = ["וְלֹא", "מְחַנְּכִין", "אוֹתָן", "קוֹדֶם", "לְשָׁנָה.", "קוֹדֶם", "לִשְׁנָתַיִם", "מְחַנְּכִין."] ∧
     (words.drop 34).take 7 = ["אֲבָל", "מְחַנְּכִין", "קוֹדֶם", "לְשָׁנָה.", "קוֹדֶם", "לִשְׁתַּיִם", "מַשְׁלִימִין."]) ∧
    (huna s ≠ yohanan s)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (h y : Bool) :
    (participant «rav-aha» = true ∧
     participant «hinena-yoma-training» = true ∧
     participant «rabbi-yaakov-b-idi» = true ∧
     participant «shimon-b-chalafta» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 21).take 3 = ["קוֹדֶם", "לִשְׁנָתַיִם", "מְחַנְּכִין."] ∧
     (words.drop 34).take 4 = ["אֲבָל", "מְחַנְּכִין", "קוֹדֶם", "לְשָׁנָה."]) ∧
    (huna h = yohanan y ↔ h = true ∧ y = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases h <;> cases y <;> decide

end Talmud.TrainingBeforeTheFast
