import VerifiedTalmud.Catalog
/-! 9:3:3. View 0 is the tanna who punishes only for the Second Pesach, 1 the one who punishes only for the First; the flag marks a default on the First rather than the Second. Each tradition reads “he shall bear his sin” of a different Pesach. View 2 punishes a default on either Pesach with extirpation. -/
namespace Talmud.KaretForTheFirstOrSecondPesach
open Catalog

def words : List String := ["אִית", "תַּנָּיֵי", "תַנֵּי.", "עַל", "הַשֵּׁינִי", "הוּא", "עָנוּשׁ", "כָּרֵת.", "עַל", "הָרִאשׁוֹן", "אֵינוֹ", "עָנוּשׁ", "כָּרֵת.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "עַל", "הָרִאשׁוֹן", "הוּא", "עָנוּשׁ", "כָּרֵת.", "עַל", "הַשֵּׁינִי", "אֵינוֹ", "עָנוּשׁ", "כָּרֵת.", "ואִית", "תַּנָּיֵי", "תַנֵּי.", "בֵּין", "עַל", "הָרִאשׁוֹן", "בֵּין", "עַל", "הַשֵּׁינִי", "עָנוּשׁ", "כָּרֵת.", "מָאן", "דְּאָמַר.", "עַל", "הָרִאשׁוֹן", "הוּא", "עָנוּשׁ", "כָּרֵת.", "חֶטְאוֹ", "יִשָּׂא", "בָרִאשׁוֹן.", "מָאן", "דְּאָמַר.", "עַל", "הַשֵּׁינִי", "הוּא", "עָנוּשׁ", "כָּרֵת.", "חֶטְאוֹ", "יִשָּׂא", "בַשֵּׁינִי.", "מָאן", "דְּאָמַר.", "בֵּין", "עַל", "הָרִאשׁוֹן", "בֵּין", "עַל", "הַשֵּׁינִי", "עָנוּשׁ", "כָּרֵת.", "חֶטְאוֹ", "יִשָּׂא", "בֵּין", "עַל", "הָרִאשׁוֹן", "בֵּין", "עַל", "הַשֵּׁינִי.", "מָאן", "דְּאָמַר.", "עַל", "הַשֵּׁינִי.", "אֵינוֹ", "עָנוּשׁ", "כָּרֵת", "אֶלָּא", "אִם", "כֵּן", "לֹא", "עָשָׂה", "אֶת", "הָרִאשׁוֹן.", "כִּי", "אֶת", "קָרְבַּן", "יי", "לֹא", "הִקְרִיב", "בְּמוֹעֲדוֹ.", "בָּרִאשׁוֹן", "חֶטְאוֹ", "יִשָּׂא.", "בַּשֵּׁינִי."]

abbrev karet (view : Nat) (missedFirst : Bool) : Bool := if view = 0 then !missedFirst else if view = 1 then missedFirst else true

theorem textualCase (m : Bool) :
    ((words.drop 2).take 5 = ["תַנֵּי.", "עַל", "הַשֵּׁינִי", "הוּא", "עָנוּשׁ"]) ∧
    (karet 0 m = !m ∧ karet 1 m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    ((words.drop 29).take 7 = ["בֵּין", "עַל", "הָרִאשׁוֹן", "בֵּין", "עַל", "הַשֵּׁינִי", "עָנוּשׁ"]) ∧
    (karet 2 m = true ∧ karet 2 true = karet 2 false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.KaretForTheFirstOrSecondPesach
