import VerifiedTalmud.Catalog
/-! 5:1:14. Read three consecutive pairs in the reported proclamation before the account of the king hearing it. The narrative gives eight parasangs. The result verifies the reported measure without inferring a physical limit on audibility. -/
namespace Talmud.GevinisCallAndAgrippasHearing
open Catalog

def words : List String := ["גְּבִינֵי", "כָרוֹז.", "שֶׁהָיָה", "מַכְרִיז", "בְּבֵית", "הַמִּקְדָּשׁ.", "מֶה", "הָיָה", "אוֹמֵר.", "הַכֹּהֲנִים", "לָעֲבוֹדָה", "וְהַלְּוִיִּם", "לְדוּכָן", "וְיִשְׂרָאֵל", "לְמַעֲמָד.", "אַגְרִיפַּס", "הַמֶּלֶךְ", "שָׁמַע", "קוֹלוֹ", "עַד", "שְׁמוֹנֶה", "פַרְסָאוֹת", "וְנָתַן", "לוֹ", "מַתָּנוֹת", "הַרְבֶּה."]

abbrev call71 (n : Nat) := (words.drop (9 + 2*n)).take 2

def inPassage (p : Person) : Bool :=
  if p = «gevini-the-crier» then decide ((words.drop 0).take 1 = ["גְּבִינֵי"]) else
  if p = «agrippa» then decide ((words.drop 15).take 1 = ["אַגְרִיפַּס"]) else
  false

theorem textualCase  :
    (inPassage «gevini-the-crier» = true ∧
     inPassage «agrippa» = true ∧
     (words.drop 9).take 6 = ["הַכֹּהֲנִים", "לָעֲבוֹדָה", "וְהַלְּוִיִּם", "לְדוּכָן", "וְיִשְׂרָאֵל", "לְמַעֲמָד."]) ∧
    (call71 0 = ["הַכֹּהֲנִים","לָעֲבוֹדָה"] ∧ call71 1 = ["וְהַלְּוִיִּם","לְדוּכָן"] ∧ call71 2 = ["וְיִשְׂרָאֵל","לְמַעֲמָד."]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «gevini-the-crier» = true ∧
     inPassage «agrippa» = true ∧
     (words.drop 15).take 11 = ["אַגְרִיפַּס", "הַמֶּלֶךְ", "שָׁמַע", "קוֹלוֹ", "עַד", "שְׁמוֹנֶה", "פַרְסָאוֹת", "וְנָתַן", "לוֹ", "מַתָּנוֹת", "הַרְבֶּה."]) ∧
    ((words.drop 19).take 3 = ["עַד","שְׁמוֹנֶה","פַרְסָאוֹת"] ∧ words[22]? = some "וְנָתַן") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GevinisCallAndAgrippasHearing
