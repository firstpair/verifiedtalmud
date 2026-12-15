import VerifiedTalmud.Catalog
/-! 9:6:2. Compare the subject tokens and the following three words, preserving the source’s pointing. The vowel and consonant dot occur in different Unicode orders. Check equal lengths and mutual character inclusion for these two specific tokens. -/
namespace Talmud.YannaisAnalogyOfStalkAndHair
open Catalog

def words : List String := ["הלכה:", "אָמַר", "רִבִּי", "יַנַּאי.", "כְּתִיב", "וְכָל", "הֶהָרִים", "אֲשֶׁר", "בַּמַּעְדֵּר", "יֵעָדֵרוּן", "לֹא", "תָבֹא", "שָׁמָּה", "יִרְאַת", "שָׁמִיר", "וָשָׁיִת.", "מָה", "הָדֵין", "בִּיזְרָא", "דְּחִיל", "מִן", "הָדֵין", "פַּרְזְלָא.", "אַף", "הָדֵין", "סְעָרָה", "דְּחִיל", "מִן", "הָדֵין", "פַּרְזְלָא."]

abbrev stalkClause := (words.drop 18).take 5
abbrev hairClause := words.drop 25

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 2).take 2 = ["רִבִּי", "יַנַּאי."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 1).take 3 = ["אָמַר", "רִבִּי", "יַנַּאי."] ∧
     (words.drop 16).take 7 = ["מָה", "הָדֵין", "בִּיזְרָא", "דְּחִיל", "מִן", "הָדֵין", "פַּרְזְלָא."] ∧
     (words.drop 23).take 7 = ["אַף", "הָדֵין", "סְעָרָה", "דְּחִיל", "מִן", "הָדֵין", "פַּרְזְלָא."]) ∧
    (stalkClause.head? ≠ hairClause.head? ∧ (stalkClause.drop 1).take 3 = (hairClause.drop 1).take 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 18).take 5 = ["בִּיזְרָא", "דְּחִיל", "מִן", "הָדֵין", "פַּרְזְלָא."] ∧
     (words.drop 25).take 5 = ["סְעָרָה", "דְּחִיל", "מִן", "הָדֵין", "פַּרְזְלָא."]) ∧
    (stalkClause[4]!.toList.length = hairClause[4]!.toList.length ∧ (stalkClause[4]!.toList.all fun c => hairClause[4]!.toList.contains c) = true ∧ (hairClause[4]!.toList.all fun c => stalkClause[4]!.toList.contains c) = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YannaisAnalogyOfStalkAndHair
