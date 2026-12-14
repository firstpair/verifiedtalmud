import VerifiedTalmud.Catalog
/-! 103b:7–10. The first flag marks an offering of the most sacred order, the second a priest unfit to take a share. Although all the flesh is burned, the verse gives the hide to the priest. He reads “that he has sacrificed” to exclude one who immersed that day, one lacking atonement and an acute mourner. Rabbi Yishmael is the Tanna of the baraita. -/
namespace Talmud.HidesOfTheMostSacred
open Catalog

def paragraph7 : List String := ["אבל", "עולה", "נאמר", "בה", "(ויקרא", "א,", "ו)", "והפשיט", "את", "העולה", "ונתח", "אותה", "לנתחיה", "יכול", "לא", "יהו", "הכהנים", "זכאין", "בעורה", "ת\"ל", "(ויקרא", "ז,", "ח)", "עור", "העולה", "אשר", "הקריב"]
def paragraph8 : List String := ["לו", "יהיה", "פרט", "לטבול", "יום", "(ומחוסר", "כיפורים)", "ואונן", "שיכול", "לא", "יזכו", "בבשר", "שהוא", "לאכילה", "יזכו", "בעור", "שאינו", "לאכילה", "ת\"ל", "לו", "יהיה", "פרט", "למחוסר", "כיפורים", "וטבול", "יום", "ואונן"]
def paragraph9 : List String := ["ות\"ק", "נמי", "תיפוק", "לי", "מדינא", "מילתא", "דאתיא", "בקל", "וחומר", "טרח", "וכתב", "לה", "קרא"]
def paragraph10 : List String := ["ורבי", "ישמעאל", "האי", "אשר", "הקריב", "מאי", "עביד", "ליה", "פרט", "לטבול", "יום", "ומחוסר", "כיפורים", "ואונן"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev hideToPriest (mostSacred unfitPriest : Bool) := mostSacred && !unfitPriest

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 67).take 2 = ["ורבי", "ישמעאל"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 23).take 4 = ["עור", "העולה", "אשר", "הקריב"]) ∧
    (hideToPriest true false = true ∧ hideToPriest false u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 75).take 6 = ["פרט", "לטבול", "יום", "ומחוסר", "כיפורים", "ואונן"]) ∧
    (hideToPriest m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.HidesOfTheMostSacred
