import VerifiedTalmud.Catalog
/-! 9:8:4. The numbers are the three letters and the thirty days between them. Three letters at thirty days each come to ninety days. The speaker with Alexa is Rebbi Mana; he is not linked because the catalog has two Sages of that name. The flags record whether the defendant stood trial and whether he fled. Only one who stood trial and fled has his property seized; otherwise the court only announces. -/
namespace Talmud.LettersBeforeConfiscation
open Catalog

def words : List String := ["כְּהָדָא", "אַלֶכְסָא.", "אֲמַר", "לוֹ", "רִבִּי", "מָנָא.", "אֲנָן", "עָבְדִין", "טָבוֹת", "סַגִיא", "מִינְּכוֹן.", "אֲנָן", "כָתְבִין", "דִּין", "מוּגְמָרִין.", "אִין", "אֲתָא", "טַבָּאוֹת.", "וְאִין", "לָא", "אֲנָן", "מַחְלִטִין", "נִיכְסַיָיא.", "אֲמַר", "לֵיהּ.", "אַף", "אֲנָן", "עָבְדִין", "כֵן.", "אֲנָן", "מְשַׁלְּחִין", "בַּתְרֵיהּ", "תְּלָת", "אִיגְרִין.", "אִין", "אֲתָא", "הָא", "טַבָּאוֹת.", "וְאִין", "לָא", "אֲנָן", "מַחְלִטִין", "נִיכְסַיָיא.", "אֲמַר", "לֵיהּ.", "הַגַּע", "עַצְמָךְ", "דַּהֲוָה", "בַאֲתָר", "רְחִיק.", "אֲנָן", "מְשַׁלְּחִין", "בַּתְרֵיהּ", "תְּלָת", "אִיגְרִין.", "חָדָא", "גַוְא", "תַּלְתִין", "וְחָדָא", "גַוְ", "תַּלְתִין", "וְחָדָא", "גַוְ", "תַּלְתִין.", "אִין", "אֲתָא", "הָא", "טַבָּאוֹת.", "וְאִילָא", "אֲנָן", "מַחְלִטִין", "נִיכְסַיָיא.", "אָמַר", "רִבִּי", "מַתַּנְיָה.", "וְהוּא", "שֶׁעָמַד", "בַּדִין", "וּבָרַח.", "אֲבָל", "אִם", "לֹא", "עָמַד", "בַּדִין", "וּבָרַח", "לֵית", "כָּאן", "מַחְלִטִין", "אֶלָּא", "מַכְרִזִין."]

abbrev waitDays (letters interval : Nat) : Nat := letters * interval
abbrev confiscate (stoodTrial fled : Bool) := stoodTrial && fled

def inPassage (p : Person) : Bool :=
  if p = «rebbi-mattaniah» then decide ((words.drop 73).take 2 = ["רִבִּי", "מַתַּנְיָה."]) else
  false

theorem textualCase  :
    (inPassage «rebbi-mattaniah» = true ∧
     (words.drop 55).take 9 = ["חָדָא", "גַוְא", "תַּלְתִין", "וְחָדָא", "גַוְ", "תַּלְתִין", "וְחָדָא", "גַוְ", "תַּלְתִין."]) ∧
    (waitDays 3 30 = 90) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s f : Bool) :
    (inPassage «rebbi-mattaniah» = true ∧
     (words.drop 75).take 4 = ["וְהוּא", "שֶׁעָמַד", "בַּדִין", "וּבָרַח."]) ∧
    (confiscate s f = true ↔ s = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

end Talmud.LettersBeforeConfiscation
