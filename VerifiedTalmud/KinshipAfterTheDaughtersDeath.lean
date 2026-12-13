import VerifiedTalmud.Catalog
/-! 3:6:1. In the case of the daughter’s death, Rabbi Yehuda preserves kinship through her surviving children. That affects the ruling precisely when the marriage tie has ended and children remain. Within this family relationship both tests release the witness only if the marriage tie has ended and no children from it survive. -/
namespace Talmud.KinshipAfterTheDaughtersDeath
open Catalog

def words : List String := ["משנה:", "וְאֵילּוּ", "הֵן", "הַקְּרוֹבִין", "אָחִיו", "וַאֲחִי", "אָבִיו", "וַאֲחִי", "אִמּוֹ", "וּבַעַל", "אֲחוֹתוֹ", "וּבַעַל", "אֲחוֹת", "אָבִיו", "וּבַעַל", "אֲחוֹת", "אִמּוֹ", "וּבַעַל", "אִמּוֹ", "וְחָמִיו", "וַאֲגִיסוֹ", "הֵן", "וּבְנֵיהֶן", "וְחַתְנֵיהֶן", "וְחוֹרְגוֹ", "לְבַדּוֹ.", "אָמַר", "רַבִּי", "יוֹסֵי", "זוֹ", "מִשְׁנַת", "רַבִּי", "עֲקִיבָה.", "אֲבָל", "מִשְׁנָה", "רִאשׁוֹנָה", "דוֹדוֹ", "וּבֶן", "דּוֹדוֹ.", "וְכָל", "הָרָאוּי", "לְיוֹרְשׁוֹ", "וְכָל", "הַקָּרוֹב", "לֹו", "בְּאוֹתָהּ", "שָׁעָה.", "הָיָה", "קָרוֹב", "וְנִתְרַחֵק", "הֲרֵי", "זֶה", "כָּשֵׁר.", "רַבִּי", "יְהוּדָה", "אוֹמֵר", "אֲפִילּוּ", "מֵתָה", "בִתּוֹ", "וְיֶשׁ", "לוֹ", "בָנִים", "מִמֶּנּוּ", "הֲרֵי", "זֶה", "קָרוֹב:"]

def current (related : Bool) := related
def extended (related survivingChildren : Bool) := related || survivingChildren

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 53).take 2 = ["רַבִּי", "יְהוּדָה"]) else
  false

theorem textualCase (r c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 47).take 6 = ["הָיָה", "קָרוֹב", "וְנִתְרַחֵק", "הֲרֵי", "זֶה", "כָּשֵׁר."] ∧
     (words.drop 53).take 13 = ["רַבִּי", "יְהוּדָה", "אוֹמֵר", "אֲפִילּוּ", "מֵתָה", "בִתּוֹ", "וְיֶשׁ", "לוֹ", "בָנִים", "מִמֶּנּוּ", "הֲרֵי", "זֶה", "קָרוֹב:"]) ∧
    (current r ≠ extended r c ↔ r = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases c <;> decide

theorem consequence (r c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 42).take 5 = ["וְכָל", "הַקָּרוֹב", "לֹו", "בְּאוֹתָהּ", "שָׁעָה."] ∧
     (words.drop 56).take 10 = ["אֲפִילּוּ", "מֵתָה", "בִתּוֹ", "וְיֶשׁ", "לוֹ", "בָנִים", "מִמֶּנּוּ", "הֲרֵי", "זֶה", "קָרוֹב:"]) ∧
    ((current r = false ∧ extended r c = false) ↔ r = false ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases c <;> decide

end Talmud.KinshipAfterTheDaughtersDeath
