import VerifiedTalmud.Catalog
/-! 1:2:8. Use seven places and count only the excess. Samuel’s statement does not identify the actual uninvited attendee with certainty. Record the actual sequence after the praise. Day zero is the crowded meeting. -/
namespace Talmud.TheEighthArrivalAndTheDeferredMeeting
open Catalog

def words : List String := ["חֲבֵירִים", "מָהוּ", "לִיכָּנֵס", "לְעִיבּוּר", "שָׁנָה.", "נִישְׁמְעִינָהּ", "מֵהָדָא.", "מַעֲשֶׂה", "בְרַבָּן", "גַּמְלִיאֵל", "שֶׁאָמַר.", "יִקְרוּנִי", "שִׁבְעָה", "זְקֵינִים", "לָעֲלִיָיה.", "וְנִכְנְסוּ", "שְׁמוֹנָה.", "אָמַר.", "מִי", "הוּא", "שֶׁנִּכְנַס", "שֶׁלֹּא", "בִרְשׁוּת.", "עָמַד", "שְׁמוּאֵל", "הַקָּטָן", "עַל", "רַגְלָיו", "וְאָמַר.", "אֲנִי", "עָלִיתִי", "שֶׁלֹּא", "בִרְשׁוּת.", "הֲלָכָה", "נִצְרְכָה", "לִי", "וְנִכְנַסְתִּי", "לִשְׁאוֹל", "עָלֶיהָ.", "אָמַר", "לוֹ", "רַבָּן", "גַּמְלִיאֵל.", "וּמָה", "אֶלְדָּד", "וּמֵידָד", "שֶׁכָּל", "יִשְׂרָאֵל", "יוֹדְעִים", "שֶׁאֵילּוּ", "הֵן", "שְׁנַיִם", "אָמַרְתִּי", "שֶׁאַתָּה", "אֶחָד", "מֵהֶן.", "וַאֲפֵילוּ", "כֵן", "לֹא", "עִיבְּרוּהָ", "בְּהַהוּא", "יוֹמָא", "וְאַפְלָגִינָה", "בְמִילֵּי", "דְאוֹרַיָיא", "וְעִבְּרוּהָ", "בְיוֹמָא", "דְבַתְרָא."]

abbrev excess (present : Nat) := present - 7
inductive Agenda where | study | intercalation deriving DecidableEq
abbrev agenda := [Agenda.study, .intercalation]

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 41).take 2 = ["רַבָּן", "גַּמְלִיאֵל."]) else
  if p = «shmuel-the-little» then decide ((words.drop 24).take 2 = ["שְׁמוּאֵל", "הַקָּטָן"]) else
  if p = «eldad-and-medad» then decide ((words.drop 44).take 2 = ["אֶלְדָּד", "וּמֵידָד"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «shmuel-the-little» = true ∧
     inPassage «eldad-and-medad» = true ∧
     (words.drop 11).take 6 = ["יִקְרוּנִי", "שִׁבְעָה", "זְקֵינִים", "לָעֲלִיָיה.", "וְנִכְנְסוּ", "שְׁמוֹנָה."]) ∧
    (excess 8 = 1 ∧ (excess n = 1 ↔ n = 8)) := by
  refine ⟨by decide, ?_⟩
  unfold excess; omega

theorem consequence  :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «shmuel-the-little» = true ∧
     inPassage «eldad-and-medad» = true ∧
     (words.drop 43).take 3 = ["וּמָה", "אֶלְדָּד", "וּמֵידָד"] ∧
     (words.drop 56).take 12 = ["וַאֲפֵילוּ", "כֵן", "לֹא", "עִיבְּרוּהָ", "בְּהַהוּא", "יוֹמָא", "וְאַפְלָגִינָה", "בְמִילֵּי", "דְאוֹרַיָיא", "וְעִבְּרוּהָ", "בְיוֹמָא", "דְבַתְרָא."]) ∧
    (agenda[0]? = some .study ∧ agenda[1]? = some .intercalation) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheEighthArrivalAndTheDeferredMeeting
