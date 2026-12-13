import VerifiedTalmud.Catalog
/-! 10:8:8. Use the time to say the first formula as a common unit and allow the additional oath phrase its own duration. The interval described for Rabbi Mana exceeds the earlier one for Rabbi Ammi only when the second phrase takes positive time. The extended formula takes exactly twice as long as the shorter one only if both clauses have equal duration. The passage specifies the words rather than a fixed number of seconds. -/
namespace Talmud.ManaAndTheTwoFormulasOfRelease
open Catalog

def words : List String := ["תַּנֵּי.", "אֵין", "נִשְׁאָלִין", "נְדָרִים", "אֶלָּא", "עֲטוּפִין", "וְיוֹשְׁבִין.", "וְהַנִּשְׁאָל", "יוֹשֵׁב.", "וְהַשּׁוֹאֵל", "צָרִיךְ", "לִהְיוֹת", "עוֹמֵד.", "מִן", "הָדֵין", "וְעָמְדוּ", "שְׁנֵי", "הָאֲנָשִׁים", "אֲשֶׁר", "לָהֶם", "הָרִיב.", "אֵין", "לִי", "עוֹמְדִין", "אֶלָּא", "נִידּוֹנין.", "שׁוֹאֵל", "הֲלָכוֹת.", "אַגָּדוֹת", "מְנַיִין.", "תַּלְמוּד", "לוֹמַר", "עָמְדוּ", "וְעָמְדוּ.", "רִבִּי", "אָחָא", "בַּר", "פַּפָּא", "סְלַק", "מִישְׁרֵי", "נִדְרָא", "דְרִבִּי", "אִימִּי.", "אִיחֵר", "בָּעֲמִידָה", "כְדֵי", "לוֹמַר.", "אֵין", "כָּאן", "נֵדֶר.", "רִבִּי", "מָנָא", "סְלַק", "מִישְׁרֵי", "נִדְרָא", "דְגַמְלִיֵיל", "דְּקוֹנְתֵּיהּ.", "אִיחֵר", "בָּעֲמִידָה", "כְדֵי", "לוֹמַר.", "אֵין", "כָּאן", "נֵדֶר", "אֵין", "כָּאן", "שְׁבוּעָה.", "רִבִּי", "מָנָא", "סְלַק", "מִישְׁרֵי", "נִדְרָא", "דְגַמְלִיאֵל", "בַּר", "בְּרֵיהּ.", "אֲמַר", "לֵיהּ.", "לָא", "תֵיעַבֵּיד", "לִי", "כְּמָה", "דָעֲבַדְתְּ", "לְסַבִּי.", "אֶלָּא", "תִיב", "לָךְ", "וָאֲנָא", "קְיַים", "לִי."]

def duration (vow oath : Nat) := vow + oath

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 41).take 2 = ["דְרִבִּי", "אִימִּי."]) else
  if p = «rabbi-mana-(ii)» then decide ((words.drop 50).take 2 = ["רִבִּי", "מָנָא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-mana-(ii)» = true ∧
     (words.drop 47).take 3 = ["אֵין", "כָּאן", "נֵדֶר."] ∧
     (words.drop 61).take 6 = ["אֵין", "כָּאן", "נֵדֶר", "אֵין", "כָּאן", "שְׁבוּעָה."]) ∧
    (duration a b > a ↔ b > 0) := by
  refine ⟨by decide, ?_⟩
  unfold duration
  omega

theorem consequence (a b : Nat) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-mana-(ii)» = true ∧
     (words.drop 57).take 10 = ["אִיחֵר", "בָּעֲמִידָה", "כְדֵי", "לוֹמַר.", "אֵין", "כָּאן", "נֵדֶר", "אֵין", "כָּאן", "שְׁבוּעָה."]) ∧
    (duration a b = 2*a ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  unfold duration
  omega

end Talmud.ManaAndTheTwoFormulasOfRelease
