import VerifiedTalmud.Catalog
/-! 5:3:6. Hold the doubt about the New Moon insertion fixed. Counting a mental departure as a physical one changes the resumption point only for a distracted worshipper who has stayed in place. Resumption at the service blessing entails neither kind of departure. Restarting at the beginning alone does not distinguish them, since either departure in isolation suffices. -/
namespace Talmud.PaziAndThePlaceOfResumption
open Catalog

def words : List String := ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "רִבִּי", "שִׁמְעוֹן", "בַּר", "אַבָּא", "בְּשֵׁם", "רִבִּי", "אֶלְעָזָר", "סָפֵק", "הִזְכִּיר", "שֶׁל", "רֹאשׁ", "חוֹדֶשׁ", "סָפֵק", "לא", "הִזְכִּיר", "מַחֲזִירִין", "אוֹתוֹ.", "לְאֵיכַן", "הוּא", "חוֹזֵר.", "שִׁמְעוֹן", "בַּר", "וָוא", "בְּשֵׁם", "רִבִּי", "יוֹחָנָן", "אִם", "עָקַר", "אֶת", "רַגְלָיו", "חוֹזֵר", "לְכַתְּחִילָּה.", "וְאִם", "לָאו", "חוֹזֵר", "לָעֲבוֹדָה.", "אָמַר", "רִבִּי", "יוּדָה", "בֶּן", "פָזִי", "הִסִּיעַ", "דַּעַת", "כְּמִי", "שֶׁעָקַר", "אֶת", "רַגְלָיו.", "וְאִילֵּין", "תַּחֲנוּנַיָּא", "צְרִיכָה."]

def restart (moved distracted : Bool) := moved || distracted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 0).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא"]) else
  if p = «rabbi-shimon-b-abba» then decide ((words.drop 4).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בַּר", "אַבָּא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 28).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-yehudah-b-pazi» then decide ((words.drop 41).take 4 = ["רִבִּי", "יוּדָה", "בֶּן", "פָזִי"]) else
  false

theorem textualCase (m d : Bool) :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabbi-shimon-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-pazi» = true ∧
     (words.drop 30).take 6 = ["אִם", "עָקַר", "אֶת", "רַגְלָיו", "חוֹזֵר", "לְכַתְּחִילָּה."] ∧
     (words.drop 36).take 4 = ["וְאִם", "לָאו", "חוֹזֵר", "לָעֲבוֹדָה."] ∧
     (words.drop 45).take 6 = ["הִסִּיעַ", "דַּעַת", "כְּמִי", "שֶׁעָקַר", "אֶת", "רַגְלָיו."]) ∧
    (restart m d ≠ m ↔ m = false ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases d <;> decide

theorem consequence (m d : Bool) :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabbi-shimon-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-pazi» = true ∧
     (words.drop 11).take 10 = ["סָפֵק", "הִזְכִּיר", "שֶׁל", "רֹאשׁ", "חוֹדֶשׁ", "סָפֵק", "לא", "הִזְכִּיר", "מַחֲזִירִין", "אוֹתוֹ."] ∧
     (words.drop 21).take 3 = ["לְאֵיכַן", "הוּא", "חוֹזֵר."] ∧
     (words.drop 36).take 4 = ["וְאִם", "לָאו", "חוֹזֵר", "לָעֲבוֹדָה."]) ∧
    ((restart m d = false ↔ m = false ∧ d = false) ∧ restart true false = restart false true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases d <;> decide

end Talmud.PaziAndThePlaceOfResumption
