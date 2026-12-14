import VerifiedTalmud.Catalog
/-! 6:4:7. The first flag marks the House of Shammai, the second a case the schools dispute; an undisputed forgotten sheaf goes to the poor. Rebbi Mana’s statement is quoted without naming him, since the catalog has two Rebbi Manas. Rebbi Mana: both schools read “it shall belong to the stranger, the orphan, and the widow”; the House of Hillel gives the disputed case to the owner. -/
namespace Talmud.ForgottenSheafVerse
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "אָבִין", "טַעֲמַיְהוּ", "דְּבֵית", "שַׁמַּאי", "לַגֵּר", "לַיָּתוֹם", "וְלָאַלְמָנָה", "יִהְיֶה.", "טַעֲמַיְהוּ", "דְּבֵית", "הִלֵּל", "לֶעָנִי", "וְלַגֵּר.", "אָמַר", "רִבִּי", "מָנָא", "שְׁנֵיהֶן", "מִקְרָא", "אֶחָד", "דָּרְשוּ", "לַגֵּר", "לַיָּתוֹם", "וְלָאַלְמָנָה", "יִהְיֶה.", "בֵּית", "שַׁמַּאי", "אוֹמְרִין", "לָעֲנִיִים", "וּבֵית", "הִלֵּל", "אוֹמְרִין", "לְבַעַל", "הַבַּיִת."]

abbrev toPoor (shammai doubtful : Bool) := !doubtful || shammai

def inPassage (p : Person) : Bool :=
  if p = «rabbi-avin-(ravin)» then decide ((words.drop 0).take 3 = ["אָמַר", "רִבִּי", "אָבִין"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 26).take 4 = ["בֵּית", "שַׁמַּאי", "אוֹמְרִין", "לָעֲנִיִים"]) ∧
    (toPoor true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 30).take 4 = ["וּבֵית", "הִלֵּל", "אוֹמְרִין", "לְבַעַל"]) ∧
    (toPoor false true = false ∧ toPoor s false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ForgottenSheafVerse
