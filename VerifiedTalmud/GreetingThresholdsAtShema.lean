import VerifiedTalmud.Catalog
/-! 2:1:1. Rank ordinary, honor and fear as zero, one and two. The conventional reading of Rabbi Meir applies the initiation threshold also to replies. Compare the reply in midsection with Rabbi Meir’s threshold for initiating at a break. -/
namespace Talmud.GreetingThresholdsAtShema
open Catalog

def words : List String := ["משנה:", "הָיָה", "קוֹרֵא", "בַתּוֹרָה", "וְהִגִּיעַ", "זְמַן", "הַמִּקְרָא", "אִם", "כִּיוֵּן", "לִבּוֹ", "יָצָא", "וְאִם", "לָאו", "לֹא", "יָצָא.", "וּבִפְרָקִים", "שׁוֹאֵל", "מִפְּנֵי", "הַכָּבוֹד", "וּמֵשִׁיב.", "וּבְאֶמְצַע", "שׁוֹאֵל", "מִפְּנֵי", "הַיִּרְאָה", "וּמֵשִׁיב", "דִּבְרֵי", "רִבִּי", "מֵאִיר.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "בְּאֶמְצַע", "שׁוֹאֵל", "מִפְּנֵי", "הַיִּרְאָה", "וּמֵשִׁיב", "מִפְּנֵי", "הַכָּבוֹד.", "וּבִפְרָקִים", "שׁוֹאֵל", "מִפְּנֵי", "הַכָּבוֹד", "וּמֵשִׁיב", "שָׁלוֹם", "לְכָל", "אָדָם."]

def threshold (who : Person) (between reply : Bool) : Nat := (if between then 1 else 2) - (if who = «rabbi-yehudah-b-ilai» ∧ reply then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 27).take 1 = ["מֵאִיר."]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 29).take 1 = ["יְהוּדָה"]) else
  false

theorem textualCase (between : Bool) (rank : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 28).take 10 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר", "בְּאֶמְצַע", "שׁוֹאֵל", "מִפְּנֵי", "הַיִּרְאָה", "וּמֵשִׁיב", "מִפְּנֵי", "הַכָּבוֹד."]) ∧
    ((threshold «rabbi-yehudah-b-ilai» between true ≤ rank ∧ rank < threshold «rabbi-meir» between true) ↔ rank = (if between then 0 else 1)) := by
  refine ⟨by decide, ?_⟩
  cases between <;> first | (change (0 ≤ rank ∧ rank < 1) ↔ rank = 0; omega) | (change (1 ≤ rank ∧ rank < 2) ↔ rank = 1; omega)

theorem consequence (judah : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 38).take 8 = ["וּבִפְרָקִים", "שׁוֹאֵל", "מִפְּנֵי", "הַכָּבוֹד", "וּמֵשִׁיב", "שָׁלוֹם", "לְכָל", "אָדָם."]) ∧
    (threshold (if judah then «rabbi-yehudah-b-ilai» else «rabbi-meir») false true = threshold «rabbi-meir» true false ↔ judah = true) := by
  refine ⟨by decide, ?_⟩
  cases judah <;> decide

end Talmud.GreetingThresholdsAtShema
