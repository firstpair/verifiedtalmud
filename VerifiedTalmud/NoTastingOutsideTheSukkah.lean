import VerifiedTalmud.Catalog
/-! 2:5:1–2. The first flag marks a casual snack, the second a traveller who takes the stricter course. Only casual eating and drinking may be done outside. He took the stricter course and tasted nothing until he reached the sukkah of Rebbi Joḥanan the scribe of Gufta. The traveller, written רב חונה, is left unnamed because the Babylonian and Jerusalem Talmud entries for that name differ. -/
namespace Talmud.NoTastingOutsideTheSukkah
open Catalog

def paragraph1 : List String := ["משנה:", "הָעוֹשֶׂה", "סוּכָּתוֹ", "בֵין", "הָאִילָנוֹת", "כְּשֵׁירָה.", "שְׁלוּחֵי", "מִצְוָה", "פְּטוּרִין", "מִן", "הַסּוּכָּה.", "חוֹלִין", "וּמְשַׁמְּשֵׁיהֶן", "פְּטוּרִין", "מִן", "הַסּוּכָּה.", "אוֹכְלִין", "וְשׁוֹתִין", "עֲרַאי", "חוּץ", "לַסּוּכָּה:"]
def paragraph2 : List String := ["הלכה:", "רַב", "חוּנָה", "אֲזַל", "לְעֵייניטַב", "לְסִימָנָה.", "מִי", "אֲתִי", "צְהָא", "גַּו", "אִיסְרָטָא", "וְלָא", "קְבִיל", "עֲלוֹי", "מִיטְעוֹם", "כְּלוּם", "עַד", "דְּעָל", "לֵיהּ", "לִמְטַלַּלְתֵיהּ", "דְּרִבִּי", "יוֹחָנָן", "סַפְרָא", "דְגוּפְתָּא."]

def words : List String := paragraph1 ++ paragraph2
abbrev mayEatOutside (casual stringent : Bool) : Bool := casual && !stringent

def inPassage (p : Person) : Bool :=
  if p = «rebbi-johanan-the-scribe-of-gufta» then decide ((words.drop 41).take 4 = ["דְּרִבִּי", "יוֹחָנָן", "סַפְרָא", "דְגוּפְתָּא."]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rebbi-johanan-the-scribe-of-gufta» = true ∧
     (words.drop 16).take 4 = ["אוֹכְלִין", "וְשׁוֹתִין", "עֲרַאי", "חוּץ"]) ∧
    (mayEatOutside true false = true ∧ mayEatOutside false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (c : Bool) :
    (inPassage «rebbi-johanan-the-scribe-of-gufta» = true ∧
     (words.drop 32).take 5 = ["וְלָא", "קְבִיל", "עֲלוֹי", "מִיטְעוֹם", "כְּלוּם"]) ∧
    (mayEatOutside c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.NoTastingOutsideTheSukkah
