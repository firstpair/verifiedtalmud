import VerifiedTalmud.Catalog
/-! 3:8:4. Use the order of the two adjacent headings in the Mishnah. The discussion gives one citation for each and reverses their order. Record only the assignment in the two ancient clauses. The encoding describes their wording without giving a contemporary rule or inferring any other parental powers. -/
namespace Talmud.TwoClausesAboutADaughter
open Catalog

def words : List String := ["הָאִישׁ", "מוֹכֵר", "אֶת", "בִּתּוֹ.", "דִּכְתִיב", "וְכִי", "יִמְכֹּר", "אִישׁ", "אֶת", "בִּתּוֹ", "לְאָמָה.", "הָאִישׁ", "מְקַדֵּשׁ", "אֶת", "בִּתּוֹ.", "דִּכְתִיב", "אֶת", "בִּתִּי", "נָתַתִּי", "לָאִישׁ", "הַזֶּה", "לְאִשָּׁה", "וַיִשְׂנָאֶהָ."]
def context3s8p1 : List String := ["משנה:", "מַה", "בֵּין", "הָאִישׁ", "לָאִשָּׁה.", "הָאִישׁ", "פּוֹרֵעַ", "וּפוֹרֵם", "וְאֵין", "הַאִשָּׁה", "פוֹרַעַת", "וּפוֹרֶמֶת.", "הָאִישׁ", "מַדִּיר", "אֶת", "בְּנוֹ", "בַּנָּזִיר", "וְאֵין", "הַאִשָּׁה", "מַדֶּרֶת", "אֶת", "בְּנָהּ", "בַּנָּזִיר.", "הָאִישׁ", "מְגַלֵּחַ", "עַל", "נְזִירוּת", "אָבִיו", "וְאֵין", "הַאִשָּׁה", "מְגַלַּחַת", "עַל", "נְזִירוּת", "אָבִיהָ.", "הָאִישׁ", "מְקַדֵּשׁ", "אֶת", "בִּתּוֹ", "וְאֵין", "הַאִשָּׁה", "מְקַדֶּשֶׁת", "אֶת", "בִּתָּהּ.", "הָאִישׁ", "מוֹכֵר", "אֶת", "בִּתּוֹ", "וְאֵין", "הַאִשָּׁה", "מוֹכֶרֶת", "אֶת", "בִּתָּהּ.", "הָאִישׁ", "נִסְקָל", "עָרוֹם", "וְאֵין", "הָאִשָּׁה", "נִסְקֶלֶת", "עֲרוּמָּה.", "הָאִישׁ", "נִתְלֶה", "וְאֵין", "הָאִשָּׁה", "נִתְלֵת.", "הָאִישׁ", "נִמְכָּר", "בְּגְנֵיבָתוֹ", "וְאֵין", "הָאִשָּׁה", "נִמְכֶּרֶת", "בְּגְנֵיבָתָהּ."]


inductive Subject where
  | sale | betrothal
  deriving DecidableEq
def mishnah : List Subject := [.betrothal, .sale]
def gloss : List Subject := [.sale, .betrothal]
def assigned (father : Bool) := if father then gloss else []

theorem reverseOrder :
    ((context3s8p1.drop 34).take 9 = ["הָאִישׁ", "מְקַדֵּשׁ", "אֶת", "בִּתּוֹ", "וְאֵין", "הַאִשָּׁה", "מְקַדֶּשֶׁת", "אֶת", "בִּתָּהּ."] ∧
     (context3s8p1.drop 43).take 9 = ["הָאִישׁ", "מוֹכֵר", "אֶת", "בִּתּוֹ", "וְאֵין", "הַאִשָּׁה", "מוֹכֶרֶת", "אֶת", "בִּתָּהּ."] ∧
     (words.drop 0).take 4 = ["הָאִישׁ", "מוֹכֵר", "אֶת", "בִּתּוֹ."] ∧
     (words.drop 11).take 4 = ["הָאִישׁ", "מְקַדֵּשׁ", "אֶת", "בִּתּוֹ."]) ∧
    (mishnah ≠ gloss ∧ mishnah.reverse = gloss ∧ mishnah.Perm gloss) := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide, by decide, List.Perm.swap _ _ _⟩

theorem sameSubjects (s : Subject) (p : Bool) :
    ((context3s8p1.drop 34).take 9 = ["הָאִישׁ", "מְקַדֵּשׁ", "אֶת", "בִּתּוֹ", "וְאֵין", "הַאִשָּׁה", "מְקַדֶּשֶׁת", "אֶת", "בִּתָּהּ."] ∧
     (context3s8p1.drop 43).take 9 = ["הָאִישׁ", "מוֹכֵר", "אֶת", "בִּתּוֹ", "וְאֵין", "הַאִשָּׁה", "מוֹכֶרֶת", "אֶת", "בִּתָּהּ."] ∧
     (words.drop 5).take 6 = ["וְכִי", "יִמְכֹּר", "אִישׁ", "אֶת", "בִּתּוֹ", "לְאָמָה."] ∧
     (words.drop 16).take 7 = ["אֶת", "בִּתִּי", "נָתַתִּי", "לָאִישׁ", "הַזֶּה", "לְאִשָּׁה", "וַיִשְׂנָאֶהָ."]) ∧
    ((s ∈ assigned p ↔ p = true) ∧ s ∈ mishnah) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

end Talmud.TwoClausesAboutADaughter
