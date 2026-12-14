import VerifiedTalmud.Catalog
/-! 3:6:2–3. One version has the sage come from the east and another from the west; each is then explained. The flags mark that each sage is his regular teacher. If only one is, he goes to that one. -/
namespace Talmud.SageFromEastOrWest
open Catalog

def paragraph2 : List String := ["הלכה:", "פיס׳.", "בָּא", "חָכָם", "מִן", "הַמִּזְרָח", "כול׳.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "בְּמַעֲרָב.", "מָאן", "דָּמַר.", "בַּמִּזְרָח.", "בְּאִילֵּין", "חֲכִימַיָּא.", "מָאן", "דָּמַר.", "בְּמַעֲרָב.", "בְּרָגִיל."]
def paragraph3 : List String := ["פיס׳.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "אִם", "הָיָה", "אֶחָד", "מֵהֶן", "כול׳.", "רִבִּי", "יְהוּדָה", "אוֹמֵר.", "[אִם", "הָיָה", "אֶחָד", "מֵהֶם", "רָגִיל", "יֵלֵךְ", "לוֹ", "אֵצֶל", "[הָרָ]גִיל", "שְׁנֵיהֶן", "רְגִילִין", "לְמָקוֹם", "שֶׁיִּרְצֶה", "יֵלֵךְ]."]

def words : List String := paragraph2 ++ paragraph3
abbrev readings : List String := ["במזרח", "במערב"]
abbrev freeChoice (firstRegular secondRegular : Bool) := firstRegular && secondRegular

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 29).take 3 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 4 = ["אִית", "תַּנָּיֵי", "תַנֵּי.", "בְּמַעֲרָב."]) ∧
    (readings.length = 2 ∧ readings.head? = some "במזרח") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 41).take 4 = ["שְׁנֵיהֶן", "רְגִילִין", "לְמָקוֹם", "שֶׁיִּרְצֶה"]) ∧
    (freeChoice a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SageFromEastOrWest
