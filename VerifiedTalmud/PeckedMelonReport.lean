import VerifiedTalmud.Catalog
/-! 8:3:34. The flags record that the melon was pecked and that its insides had decayed. The report joins the two conditions. Take the ten people who ate as the total and follow the report that they died. -/
namespace Talmud.PeckedMelonReport
open Catalog

def words : List String := ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "בְשֵׁם", "רִבִּי", "חִיָיא", "בַּר", "בָּא", "אֲבַטִּיחַ", "שֶׁנִּיקַּר", "שֶׁנִּיתְמַסְמְסוּ", "בְנֵי", "מֵיעֵיהָ", "אָסוּר.", "חַד", "בַּר", "נַשׁ", "הֲוָה", "טָעִין", "מֶלַפֶּפּוֹן", "נָקוּר", "וָאַכִּיל", "מִינֵיהּ", "לָעֲשָׂרָה", "בְנֵי", "נַשׁ", "וּמוֹתוֹן.", "עָבְרַת", "רִירִין", "עֲלוֹי", "וּפְסַקְתֵּיהּ."]

abbrev forbidden (pecked decayed : Bool) := pecked && decayed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 1).take 3 = ["יַעֲקֹב", "בַּר", "אָחָא"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 6).take 3 = ["חִיָיא", "בַּר", "בָּא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 9).take 5 = ["אֲבַטִּיחַ", "שֶׁנִּיקַּר", "שֶׁנִּיתְמַסְמְסוּ", "בְנֵי", "מֵיעֵיהָ"]) ∧
    (forbidden a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (e d : Nat) :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 22).take 5 = ["וָאַכִּיל", "מִינֵיהּ", "לָעֲשָׂרָה", "בְנֵי", "נַשׁ"]) ∧
    (e = 10 → d = e → e - d = 0) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PeckedMelonReport
