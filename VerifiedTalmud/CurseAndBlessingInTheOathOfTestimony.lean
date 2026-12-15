import VerifiedTalmud.Catalog
/-! 35a:21–22. The first flag marks Rabbi Meir’s view, the second an explicit curse such as “God shall strike you”. Such a curse is the oath written in the Torah, so all hold the witnesses liable. The first flag marks Rabbi Meir’s view, the second an explicit curse. For a blessing that only implies a curse, Rabbi Meir holds the witnesses liable and the Rabbis exempt them. ר״מ is Rabbi Meir. -/
namespace Talmud.CurseAndBlessingInTheOathOfTestimony
open Catalog

def paragraph21 : List String := ["המקלל", "עצמו", "וחבירו", "בכולן", "עובר", "בלא", "תעשה", "(דברים", "כח,", "כב)", "יככה", "ה'", "אלהים", "וכן", "יככה", "אלהים", "זו", "היא", "אלה", "הכתובה", "בתורה"]
def paragraph22 : List String := ["אל", "יכך", "ויברכך", "וייטיב", "לך", "ר\"מ", "מחייב", "וחכמים", "פוטרין:"]

def words : List String := paragraph21 ++ paragraph22
abbrev liable (meir explicitCurse : Bool) : Bool := explicitCurse || meir

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 26).take 2 = ["ר\"מ", "מחייב"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 16).take 5 = ["זו", "היא", "אלה", "הכתובה", "בתורה"]) ∧
    (liable m true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 23).take 3 = ["ויברכך", "וייטיב", "לך"]) ∧
    (liable true false = true ∧ liable false false = false ∧ liable r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.CurseAndBlessingInTheOathOfTestimony
