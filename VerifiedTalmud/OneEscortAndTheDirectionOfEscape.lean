import VerifiedTalmud.Catalog
/-! 6:3:2–3. Combine the two-person exclusion with the direction test in the escape case. Assume one or two escorts. If two people were sent, the exclusion already explains the result. Test when every negative result implies a return. -/
namespace Talmud.OneEscortAndTheDirectionOfEscape
open Catalog

def paragraph2 : List String := ["הלכה:", "וְשִׁלַּח", "בְּיַד", "אִישׁ.", "לְהַכְשִׁיר", "אֶת", "הַזָּר.", "עִתִּי.", "שֶׁיְּהֵא", "עָתִיד.", "עִתִּי.", "שֶׁיְּהֵא", "מְזוּמָּן.", "עִתִּי.", "אַף", "בַּשַּׁבָּת.", "עִתִּי.", "אַף", "בְּטוּמְאָה.", "לֹא", "הוּא", "עָתִיד", "הוּא", "מְזוּמָּן.", "אֶלָּא", "שֶׁלֹּא", "יְשַׁלְּחֶנּוּ", "בְיַד", "שְׁנַיִם.", "שִׁילָּחוֹ", "בְיַד", "שְׁנַיִם", "מָהוּ", "שֶׁיְּטַמֵּא", "בְגָדִים.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "וְהַמְשַׁלֵּחַ.", "לֹא", "הַמְשַׁלֵּחַ", "אֶת", "הַמִּשְׁתַּלֵּחַ.", "הָדָא", "אָמְרָה.", "שִׁילָּחוֹ", "בְיַד", "שְׁנַיִם", "אֵינוֹ", "מְטַמֵּא", "בְגָדִים."]
def paragraph3 : List String := ["בָּרַח", "דֶּרֶךְ", "הֲלִיכָה", "מְטַמֵּא", "בְגָדִים.", "דֶּרֶךְ", "חֲזִירָה", "אֵינוֹ", "מְטַמֵּא", "בְגָדִים."]

def words : List String := paragraph2 ++ paragraph3
abbrev garments2110 (two outward : Bool) := !two && outward

theorem textualCase (t : Bool) :
    ((words.drop 45).take 6 = ["שִׁילָּחוֹ", "בְיַד", "שְׁנַיִם", "אֵינוֹ", "מְטַמֵּא", "בְגָדִים."] ∧
     (words.drop 51).take 10 = ["בָּרַח", "דֶּרֶךְ", "הֲלִיכָה", "מְטַמֵּא", "בְגָדִים.", "דֶּרֶךְ", "חֲזִירָה", "אֵינוֹ", "מְטַמֵּא", "בְגָדִים."]) ∧
    (garments2110 t true ≠ garments2110 t false ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    ((words.drop 45).take 6 = ["שִׁילָּחוֹ", "בְיַד", "שְׁנַיִם", "אֵינוֹ", "מְטַמֵּא", "בְגָדִים."] ∧
     (words.drop 56).take 5 = ["דֶּרֶךְ", "חֲזִירָה", "אֵינוֹ", "מְטַמֵּא", "בְגָדִים."]) ∧
    ((∀ o, garments2110 t o = false → o = false) ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.OneEscortAndTheDirectionOfEscape
