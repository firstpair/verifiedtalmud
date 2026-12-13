import VerifiedTalmud.Catalog
/-! 1:1:17. Combine the height condition Rav Yehuda reports from Shmuel with Rabbi Zeira’s distance from the wall. For integral handbreadths the admissible region starts four from the wall and ends at height nine. Orientation is held fixed. Starting in the region satisfying both requirements, moving a single handbreadth closer breaks the distance rule precisely at the four-handbreadth boundary. -/
namespace Talmud.HeightAndDistanceFromTheWall
open Catalog

def words : List String := ["הֶעָנִי", "חַיָיב", "וּבַעַל", "הַבַּיִת", "פָּטוּר.", "רַב", "יְהוּדָה", "בְשֵׁם", "שְׁמוּאֵל.", "וְהִיא", "שֶׁתְּהֵא", "יָדוֹ", "שֶׁלְּעָנִי", "בְּתוֹךְ", "עֲשָׂרָה", "לַקַּרְקַע.", "אָמַר", "רִבִּי", "זְעִירָא.", "בְּרָחוֹק", "מִן", "הַכּוֹתֶל", "ד׳.", "אֲבָל", "אִם", "אֵינוֹ", "רָחוֹק", "מִן", "הַכּוֹתֶל", "אַרְבָּעָה", "כַּרְמְלִית", "הוּא.", "רִבִּי", "לָּעְזָר", "בְּשֵׁם", "רִבִּי", "שִׁמְעוֹן", "כַּרְסָנָה.", "בְּשֶׁהָיוּ", "פָנָיו", "הֲפוּכוֹת", "לַפְּלַטְיָא.", "אֲבָל", "אִם", "הָיוּ", "פָנָיו", "הֲפוּכוֹת", "לַכּוֹתֶל", "כַּרְמְלִית", "הִיא."]

def geometry (height distance : Nat) := height < 10 ∧ 4 ≤ distance

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 5).take 2 = ["רַב", "יְהוּדָה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 8).take 1 = ["שְׁמוּאֵל."]) else
  if p = «rav-zera» then decide ((words.drop 17).take 2 = ["רִבִּי", "זְעִירָא."]) else
  false

theorem textualCase (h d : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 13).take 3 = ["בְּתוֹךְ", "עֲשָׂרָה", "לַקַּרְקַע."] ∧
     (words.drop 19).take 4 = ["בְּרָחוֹק", "מִן", "הַכּוֹתֶל", "ד׳."] ∧
     (words.drop 23).take 9 = ["אֲבָל", "אִם", "אֵינוֹ", "רָחוֹק", "מִן", "הַכּוֹתֶל", "אַרְבָּעָה", "כַּרְמְלִית", "הוּא."]) ∧
    (geometry h d ↔ h ≤ 9 ∧ 4 ≤ d) := by
  refine ⟨by decide, ?_⟩
  unfold geometry
  omega

theorem consequence (h d : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 13).take 3 = ["בְּתוֹךְ", "עֲשָׂרָה", "לַקַּרְקַע."] ∧
     (words.drop 19).take 4 = ["בְּרָחוֹק", "מִן", "הַכּוֹתֶל", "ד׳."]) ∧
    (geometry h d → (¬ geometry h (d-1) ↔ d = 4)) := by
  refine ⟨by decide, ?_⟩
  unfold geometry
  omega

end Talmud.HeightAndDistanceFromTheWall
