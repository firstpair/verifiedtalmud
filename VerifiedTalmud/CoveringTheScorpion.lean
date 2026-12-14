import VerifiedTalmud.Catalog
/-! 16:8:1. The first flag says the covering protects against harm, as from fire, excrement or a scorpion’s sting; the second records a fear of liability for a sin offering. The case came before him in ‘Arav, and he feared the man might owe a sin offering, so the permission is doubtful on that report. -/
namespace Talmud.CoveringTheScorpion
open Catalog

def words : List String := ["משנה:", "כּוֹפִין", "קְעָרָה", "עַל", "גַּבֵּי", "הַנֵּר", "בִּשְׁבִיל", "שֶׁלֹּא", "תֶאֱחוֹז", "בַּקּוֹרָה", "וְעַל", "צוֹאָה", "שֶׁל", "קָטָן", "וְעַל", "עַקְרָב", "שֶׁלֹּא", "תִישָּׁךְ.", "אָמַר", "רִבִּי", "יְהוּדָה", "מַעֲשֶׂה", "בָא", "לִפְנֵי", "רַבָּן", "יוֹחָנָן", "בֶּן", "זַכַּאי", "בַּעֲרָב", "וְאָמַר", "חוֹשְׁשַׁנִי", "אֲנִי", "לוֹ", "מֵחַטָּאת:"]

abbrev permitted (protective feltLiability : Bool) : Bool := protective && !feltLiability

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 18).take 4 = ["אָמַר", "רִבִּי", "יְהוּדָה", "מַעֲשֶׂה"]) else
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 23).take 5 = ["לִפְנֵי", "רַבָּן", "יוֹחָנָן", "בֶּן", "זַכַּאי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 1).take 9 = ["כּוֹפִין", "קְעָרָה", "עַל", "גַּבֵּי", "הַנֵּר", "בִּשְׁבִיל", "שֶׁלֹּא", "תֶאֱחוֹז", "בַּקּוֹרָה"]) ∧
    (permitted true false = true ∧ permitted false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 30).take 4 = ["חוֹשְׁשַׁנִי", "אֲנִי", "לוֹ", "מֵחַטָּאת:"]) ∧
    (permitted true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CoveringTheScorpion
