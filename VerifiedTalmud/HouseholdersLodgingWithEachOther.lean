import VerifiedTalmud.Catalog
/-! 2:2:3. The flags mark that guest and host are private householders. Rebbi Judah (the Tanna Rabbi Yehuda bar Ilai, as in the baraita) says they never refrained. They put their produce in order (tithed it) in their own houses. -/
namespace Talmud.HouseholdersLodgingWithEachOther
open Catalog

def words : List String := ["תַּנִּי", "אָמַר", "רִבִּי", "יוּדָה", "מִימֵיהֶן", "שֶׁל", "בַּעֲלֵי", "בַּתִּים", "לֹא", "נִמְנְעוּ", "לִהְיוֹת", "מִתְאָרְחִין", "אֶצֶל", "בַּעֲלֵי", "בַּתִּים", "חֲבֵירֵיהֶם.", "אַף", "עַל", "פִּי", "כֵּן", "נוֹהֲגִין", "הָיוּ", "בְּפֵירוֹתֵיהֶן", "מְתוּקָּנִין", "לְתוֹךְ", "בָּתֵּיהֶן."]

abbrev lodges (guestHouseholder hostHouseholder : Bool) : Bool := guestHouseholder && hostHouseholder
abbrev tithedFirst (atHome householder : Bool) : Bool := atHome && householder

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 1 = ["יוּדָה"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 8).take 7 = ["לֹא", "נִמְנְעוּ", "לִהְיוֹת", "מִתְאָרְחִין", "אֶצֶל", "בַּעֲלֵי", "בַּתִּים"]) ∧
    (lodges true true = true ∧ lodges false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 20).take 5 = ["נוֹהֲגִין", "הָיוּ", "בְּפֵירוֹתֵיהֶן", "מְתוּקָּנִין", "לְתוֹךְ"]) ∧
    (tithedFirst true true = true ∧ tithedFirst false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.HouseholdersLodgingWithEachOther
