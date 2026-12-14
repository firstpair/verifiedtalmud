import VerifiedTalmud.Catalog
/-! 19b:10–11. The flag marks a ruling that requires awareness at the outset. The Gemara explains that Reish Lakish chose Rabbi Yishmael to teach that he does not require initial awareness, whereas the ruling could otherwise be set as Rabbi’s. Plain Rabbi Yishmael is taken as Rabbi Yishmael ben Elisha. The flags mark a requirement from a verse and from tradition. Since no verse is free for him, one might think he still requires it by tradition; the statement teaches that he requires it from neither. -/
namespace Talmud.IshmaelNeedsNoInitialAwareness
open Catalog

def paragraph10 : List String := ["אלא", "לריש", "לקיש", "אדמוקים", "ליה", "כר'", "ישמעאל", "נוקמה", "כרבי", "הא", "קא", "משמע", "לן", "דרבי", "ישמעאל", "לא", "בעי", "ידיעה", "בתחלה"]
def paragraph11 : List String := ["פשיטא", "דלא", "בעי", "מדלא", "מייתרי", "ליה", "קראי", "(ויקרא", "ה,", "ב)", "ונעלם", "דמיחייב", "על", "העלם", "מקדש", "מהו", "דתימא", "כי", "לית", "ליה", "מקראי", "אבל", "מגמרא", "אית", "ליה", "קמ\"ל:"]

def words : List String := paragraph10 ++ paragraph11
def establishedAs (needsInitialAwareness : Bool) : Option Person := if needsInitialAwareness then some «rabi» else some «rabbi-yishmael-b-elisha»
abbrev requiresInitial (fromVerse fromTradition : Bool) := fromVerse || fromTradition

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 3 = ["אלא", "לריש", "לקיש"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 13).take 2 = ["דרבי", "ישמעאל"]) else
  if p = «rabi» then decide ((words.drop 7).take 2 = ["נוקמה", "כרבי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 9).take 10 = ["הא", "קא", "משמע", "לן", "דרבי", "ישמעאל", "לא", "בעי", "ידיעה", "בתחלה"]) ∧
    (establishedAs false = some «rabbi-yishmael-b-elisha» ∧ establishedAs true = some «rabi») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 34).take 10 = ["מהו", "דתימא", "כי", "לית", "ליה", "מקראי", "אבל", "מגמרא", "אית", "ליה"]) ∧
    (requiresInitial false false = false ∧ requiresInitial false true = true ∧ requiresInitial true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.IshmaelNeedsNoInitialAwareness
