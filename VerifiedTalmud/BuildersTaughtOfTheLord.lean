import VerifiedTalmud.Catalog
/-! 28b:8. The first flag marks Torah scholars, the second those taught of the Lord. Scholars increase peace in the world. Rabbi Elazar quoting Rabbi Ḥanina is taken to be the Amora Rabbi Elazar ben Pedat, and Rabbi Ḥanina to be Rabbi Ḥanina bar Ḥama. The verse says great shall be the peace of your children, read as your builders, the scholars who are taught of the Lord. -/
namespace Talmud.BuildersTaughtOfTheLord
open Catalog

def words : List String := ["א\"ר", "אלעזר", "א\"ר", "חנינא", "תלמידי", "חכמים", "מרבים", "שלום", "בעולם", "שנאמר", "(ישעיהו", "נד,", "יג)", "וכל", "בניך", "למודי", "ה'", "ורב", "שלום", "בניך:"]

abbrev increasePeace (scholars taughtOfLord : Bool) : Bool := scholars && taughtOfLord

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 1 = ["אלעזר"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 3).take 1 = ["חנינא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 4).take 5 = ["תלמידי", "חכמים", "מרבים", "שלום", "בעולם"]) ∧
    (increasePeace true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 17).take 3 = ["ורב", "שלום", "בניך:"]) ∧
    (increasePeace s true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BuildersTaughtOfTheLord
