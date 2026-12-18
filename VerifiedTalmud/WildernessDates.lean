import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WildernessDates
open Catalog
set_option autoImplicit false

/-! DISPUTE isolate Rav Hisda's chronological objection.
MODEL markers 10 and 11 without reconstructing the full calendar. -/
def supports (p : Person) (date : Nat) :=
  p = «rabbi-bannaah» ∧ date = 11

def precedes (whenCounted date : Nat) := whenCounted < date

def attribution10 : List String := ["רִבִּי", "יוֹחָנָן", "אָמַר", "בְּשֵׁם", "רִבִּי", "בְּנָיָיה.", "יִשְׂרָאֵל", "עָרֵל", "מַזִּין", "עָלָיו.", "שֶׁכֵּן", "מָצִינוּ", "שֶׁקִּיבְּלוּ", "אֲבֹתֵינוּ", "בַּמִּדְבָּר", "הַזָּיַית", "עֲרֵלִים.", "אָמַר", "רַב", "חִסְדָּא.", "אַתְיָיא", "כְּמָאן", "דְּאָמַר.", "בְּי̇א̇", "מָלוּ.", "בְּרַם", "כְּמָאן", "דְּאָמַר.", "בָּעֲשִׂירִי", "מָלוּ.", "לֹא", "מָנוּ", "הַזָּיַית", "עֲרֵילִים.", "אָמַר", "רִבִּי", "אָבִין.", "מִכָּל", "מָקוֹם", "לֹא", "מָנוּ", "הַזָּיַית", "עֲרֵילִים.", "רִבִּי", "אֶלְעָזָר", "בְּשֵׁם", "רִבִּי", "חֲנִינָה.", "מַעֲשֶׂה", "בְּכֹהֵן", "עָרֵל", "שֶׁהוּזָּה", "וְהוּכְשְׁרוּ", "הַזָּיוֹתָיו.", "תַּנֵּי.", "רִבִּי", "אֱלִיעֶזֶר", "בֵּן", "יַעֲקֹב", "אוֹמֵר.", "אִיסְטְרָטִיּוֹת", "וְשׁוֹמְרֵי", "צִירִים", "הָיוּ", "בִירוּשָׁלַיִם", "וְטָבְלוּ", "וְאָכְלוּ", "פִּסְחֵיהֶם", "לָעֶרֶב."]

def participant (p : Person) : Bool :=
  if p = «rabbi-bannaah» then decide ((attribution10.drop 4).take 2 = ["רִבִּי", "בְּנָיָיה."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution10.drop 0).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rav-chisda» then decide ((attribution10.drop 18).take 2 = ["רַב", "חִסְדָּא."]) else
  if p = «rabbi-avin-unspecified» then decide ((attribution10.drop 35).take 2 = ["רִבִּי", "אָבִין."]) else
  if p = «rabbi-elazar-b-pedat» then decide ((attribution10.drop 43).take 2 = ["רִבִּי", "אֶלְעָזָר"]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution10.drop 46).take 2 = ["רִבִּי", "חֲנִינָה."]) else
  if p = «eliezer-ben-yaakov-guards» then decide ((attribution10.drop 55).take 4 = ["רִבִּי", "אֱלִיעֶזֶר", "בֵּן", "יַעֲקֹב"]) else
  false

theorem distinguishing_marker (n : Nat) :
    (participant «rabbi-bannaah» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rav-chisda» = true ∧
     participant «rabbi-avin-unspecified» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «eliezer-ben-yaakov-guards» = true) ∧
    ((precedes n 11 ∧ ¬precedes n 10) ↔ n = 10) := by
  refine ⟨by decide, ?_⟩
  unfold precedes
  omega

theorem matching_test (n : Nat) :
    (participant «rabbi-bannaah» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rav-chisda» = true ∧
     participant «rabbi-avin-unspecified» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «eliezer-ben-yaakov-guards» = true) ∧
    ((∀ d, d = 10 ∨ d = 11 → (supports «rabbi-bannaah» d ↔ precedes n d)) ↔ n = 10) := by
  refine ⟨by decide, ?_⟩
  simp [supports,precedes]
  omega

theorem no_shared_marker :
    (participant «rabbi-bannaah» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rav-chisda» = true ∧
     participant «rabbi-avin-unspecified» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «eliezer-ben-yaakov-guards» = true) ∧
    (¬∃ n, precedes n 10 ∧ (∀ d, d = 10 ∨ d = 11 →
      (supports «rabbi-bannaah» d ↔ precedes n d))) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨n,h,k⟩
  have := (matching_test n).2.mp k
  unfold precedes at h
  omega

end Talmud.WildernessDates
