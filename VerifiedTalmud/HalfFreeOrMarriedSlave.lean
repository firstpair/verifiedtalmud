import VerifiedTalmud.Catalog
/-! 1:1:33. A true first flag selects Rabbi Akiva’s reading. The second marks the half-free woman betrothed to a free man, as against the Canaanite slave married to a Hebrew slave. The two readings pick out different women. Only these two cases are compared. -/
namespace Talmud.HalfFreeOrMarriedSlave
open Catalog

def words : List String := ["מָהוּ", "שֶׁתִּקְנֶה", "עַצְמָהּ", "בְּמִיתַת", "רַבָּהּ", "וּבְהַשְׁלִים", "שֵׁשׁ.", "מַה", "צְרִיכָה", "לֵיהּ.", "כְּרִבִּי", "עֲקִיבָה.", "דְּרִבִּי", "עֲקִיבָה", "אָמַר.", "בְּשֶׁחֶצְיָיהּ", "שִׁפְחָה", "וְחֶצְיָיהּ", "בַּת", "חוֹרִין", "בִּמְאוֹרֶסֶת", "לְבֶן", "חוֹרִין", "הַכָּתוּב", "מְדַבֵּר.", "בְּרַם", "כְּרִבִּי", "יִשְׁמָעֵאל", "צְרִיכָה", "לֵיהּ.", "דְּרִבִּי", "יִשְׁמָעֵאל", "אָמַר.", "שִׁפְחָה", "כְּנַעֲנִית", "הַנְּשׂוּאָה", "לְעֶבֶד", "עִבְרִי", "הַכָּתוּב", "מְדַבֵּר.", "אִם", "נִישּׂוּאֵי", "תוֹרָה", "הֵן", "אִם", "אֲדוֹנָיו", "יִתֵּן", "לוֹ", "אִשָּׁה.", "לֹא", "צוֹרְכָה", "דְלֹא.", "מָהוּ", "שֶׁתִקְנֶה", "עַצְמָהּ", "בְּמִיתַת", "רַבָּהּ", "וּבְהִשְׁלִים", "שֵׁשׁ.", "וּכְמָאן", "דְּאָמַר.", "אֵין", "עֶבֶד", "עִבְרִי", "עוֹבֵד", "אֶת", "הַיּוֹרֵשׁ."]

abbrev fits (akiva halfFree : Bool) := akiva == halfFree

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 13).take 1 = ["עֲקִיבָה"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 27).take 1 = ["יִשְׁמָעֵאל"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 15).take 9 = ["בְּשֶׁחֶצְיָיהּ", "שִׁפְחָה", "וְחֶצְיָיהּ", "בַּת", "חוֹרִין", "בִּמְאוֹרֶסֶת", "לְבֶן", "חוֹרִין", "הַכָּתוּב"]) ∧
    (fits true h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (a h : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 33).take 6 = ["שִׁפְחָה", "כְּנַעֲנִית", "הַנְּשׂוּאָה", "לְעֶבֶד", "עִבְרִי", "הַכָּתוּב"]) ∧
    (fits a h ≠ fits (!a) h) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases h <;> decide

end Talmud.HalfFreeOrMarriedSlave
