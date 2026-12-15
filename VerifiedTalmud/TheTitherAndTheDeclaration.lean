import VerifiedTalmud.Catalog
/-! 1:4:3. Preserve the Jerusalem Talmud’s wording and leave the numbered identities of Rebbi Mana unresolved. Separate the instruction to stand and speak from the first-person declaration. -/
namespace Talmud.TheTitherAndTheDeclaration
open Catalog

def words : List String := ["חַד", "בַּר", "נַשׁ", "הֲוָה", "מַפִּיק", "מַעְשְׂרוֹי", "כְתִיקֻּנָן.", "אָמַר", "לֵיהּ", "רִבִּי", "מָנָא.", "קוּם", "אֱמוֹר", "בִּעַרְתִּי", "הַקּוֹדֶשׁ", "מִן", "הַבַּיִת."]

abbrev speaker := (words.drop 9).take 2
abbrev instruction := words.drop 11

theorem textualCase  :
    ((words.drop 0).take 7 = ["חַד", "בַּר", "נַשׁ", "הֲוָה", "מַפִּיק", "מַעְשְׂרוֹי", "כְתִיקֻּנָן."] ∧
     (words.drop 7).take 4 = ["אָמַר", "לֵיהּ", "רִבִּי", "מָנָא."]) ∧
    (speaker = ["רִבִּי","מָנָא."]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 6 = ["קוּם", "אֱמוֹר", "בִּעַרְתִּי", "הַקּוֹדֶשׁ", "מִן", "הַבַּיִת."]) ∧
    (instruction.take 2 = ["קוּם","אֱמוֹר"] ∧ instruction.drop 2 = ["בִּעַרְתִּי","הַקּוֹדֶשׁ","מִן","הַבַּיִת."]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTitherAndTheDeclaration
