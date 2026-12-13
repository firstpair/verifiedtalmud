import VerifiedTalmud.Catalog
/-! 4:4:4. In the opening timing distinction, after worship has occurred the immediate and deferred rules yield the same prohibition. Rabbi Zeira removes the connective. Once both objects have been worshipped, their current prohibition alone cannot determine the different answers about annulment. -/
namespace Talmud.ZeiraSeparatesNullification
open Catalog

def words : List String := ["עֲבוֹדָה", "זָרָה", "שֶׁלְּנָכְרִי", "אֲסוּרָה", "מִיָּד", "לְפִיכָךְ", "יֵשׁ", "לָהּ", "בִּיטּוּל.", "וְשֶׁלְּיִשְׂרָאֵל", "מִשֶּׁתֵּיעָבֵד", "לְפִיכָךְ", "אֵין", "לָהּ", "בִּיטּוּל.", "אָמַר", "רִבִּי", "זְעִירָא.", "לֵית", "כָּאן", "לְפִיכָךְ.", "אֶלָּא", "אֵין", "לָהּ", "בִּיטּוּל", "וְיֵשׁ", "לָהּ", "בִּיטּוּל.", "עֲבוֹדָה", "זָרָה", "שֶׁלְּנָכְרִי", "אֲסוּרָה", "מִיָּד.", "דִּכְתֵיב", "אַבֵּד", "תְּאַבְּדוּן.", "מִיָּד.", "וְשֶׁלְּיִשְׂרָאֵל", "עַד", "שֶׁתֵּיעָבֵד.", "דִּכְתִיב", "אָרוּר", "הָאִישׁ", "אֲשֶׁר", "יַעֲשֶׂה", "פֶסֶל", "וּמַסֵּכָה", "וגו׳.", "לִכְשֶׁיָּשִׂים.", "וְאִית", "דְּמַחְלִפִין", "לֵיהּ.", "עֲבוֹדָה", "זָרָה", "שֶׁלְּיִשְׂרָאֵל", "אֲסוּרָה", "מִיָּד.", "דִּכְתִיב", "אָרוּר", "הָאִישׁ.", "וְשֶׁלְּנָכְרִי", "עַד", "שֶׁתֵּיעָבֵד.", "דִּכְתִיב", "אַבֵּד", "תְּאַבְּדוּן", "אֶת", "כָּל", "הַמְּקֹמוֹת", "אֲשֶׁר", "עָבְדוּ", "שָׁם", "הַגּוֹיִם.", "רִבִּי", "יִצְחָק", "בַּר", "נַחְמָן", "בְשֵׁם", "שְׁמוּאֵל", "שָׁמַע", "לָהּ", "מִן", "הָדָא.", "אִם", "יָרַשְׁתּוֹ", "כְּשֶׁהוּא", "אֱלוֹהַּ", "בָּאֵשׁ", "תִּשְׂרֹפוּ.", "וְאִם", "לָאו", "אֲשֶׁר", "אַתֶּם", "יוֹרְשִׁים", "אֹתָם", "אֶת", "אֱלֹהֵיהֶם.", "רִבִּי", "יוֹחָנָן", "בְּשֵׁם", "רִבִּי", "יַנַּאי", "שָׁמַע", "לוֹן", "מִן", "הָדָא.", "לֹא", "תַחְמוֹד", "כֶּסֶף", "וְזָהָב", "עֲלֵיהֶם.", "אַתְּ", "אֵין", "אַתְּ", "חוֹמֵד", "וְלוֹקֵחַ.", "אֲחֵרִים", "חוֹמְדִין", "וְאַתְּ", "לוֹקֵחַ."]

def active (immediate worshipped : Bool) := immediate || worshipped

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 16).take 2 = ["רִבִּי", "זְעִירָא."]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 28).take 5 = ["עֲבוֹדָה", "זָרָה", "שֶׁלְּנָכְרִי", "אֲסוּרָה", "מִיָּד."] ∧
     (words.drop 37).take 3 = ["וְשֶׁלְּיִשְׂרָאֵל", "עַד", "שֶׁתֵּיעָבֵד."]) ∧
    (active true w = active false w ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     (words.drop 18).take 10 = ["לֵית", "כָּאן", "לְפִיכָךְ.", "אֶלָּא", "אֵין", "לָהּ", "בִּיטּוּל", "וְיֵשׁ", "לָהּ", "בִּיטּוּל."]) ∧
    (¬ (∃ f : Bool → Bool, f (active true true) = true ∧ f (active false true) = false)) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f, h, g⟩
  change f true = true at h
  change f true = false at g
  simp_all

end Talmud.ZeiraSeparatesNullification
